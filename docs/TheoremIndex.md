# CBF 理论库定理索引

[项目首页](../README.md) · [按原书查进度](BookMap.md) · [第 3 章覆盖表](Chapter3Coverage.md) · [假设与反例](Assumptions.md) · [调用示例](LibraryUsage.md) · [定理入库标准](TheoremAdmission.md) · [维护规则](#maintenance)

每条主库公开具名定理或引理都有独立编号。按下表选择要证明的结论，也可用 Ctrl+F 搜索中文、英文、编号或 Lean 名称。条目中的完整声明名链接到源码对应行，复制名称即可在 Lean 中查询。

**[第 8.2.3.2 节 · 高阶安全恢复](Chapter8Coverage.md#degree8232)**　新增 38 条，全库共 1832 条。查阅[正阶](#foc-203)、[递推](#foc-211)、[控制能力](#foc-217)、[单段恢复](#foc-223)及[多段时限](#foc-232)。主结论见 [FOC-240](#foc-240)，限制见[反例 179](Assumptions.md#positive-degree-179)及[反例 180](Assumptions.md#recovery-authority-180)。

**[第 8.2.3.1 节 · 一阶安全恢复](Chapter8Coverage.md#robust8231)**　本节 40 条。查阅[扰动裕量](#foc-163)、[首次到达](#foc-172)、[恢复约束](#foc-181)、[最优解](#foc-184)、[积分目标](#foc-193)和[切换](#foc-197)。见[反例 176](Assumptions.md#recovery-rate-176)、[177](Assumptions.md#recovery-noise-177)、[178](Assumptions.md#recovery-attainment-178)。

**[第 8.2.2.3 节 · 联合控制器](Chapter8Coverage.md#rows8223)**　本节 29 条。查阅[共同输入](#foc-134)、[联合 QP](#foc-141)、[积分最优](#foc-149)和[采样保持](#foc-156)。见[反例 174](Assumptions.md#ocbf-hold-174)和[反例 175](Assumptions.md#ocbf-cost-175)。

**[第 8.2.2.2 节 · 硬安全](Chapter8Coverage.md#hard8222)**　本节 27 条。查阅[闭球裕量与高阶比较](#foc-107)、[式 (8.24)–(8.26)](#foc-111)、[沿解安全](#foc-119)和[共同输入](#foc-129)。见[反例 172](Assumptions.md#hard-noise-172)和[反例 173](Assumptions.md#lower-noise-173)。

**[第 8.2.2 节引言与第 8.2.2.1 节 · 开发版](Chapter8Coverage.md#physical822)**　本节 36 条。查阅[式 (8.15) 物理跟踪](#foc-071)、[参考一致性](#foc-076)、[实际导数](#foc-089)、[误差界与收敛](#foc-097)及[沿解估计](#foc-102)。[反例 171](Assumptions.md#frozen-target-171)检验冻结时变参考的影响。

**[第 8.2.1 节 · 开发版](Chapter8Coverage.md#hamiltonian)**　本节 39 条。按问题查阅[哈密顿函数与互补 FOC-032–043](#foc-032)、[迁移与充分性 FOC-044–050](#foc-044)、[变分与必要性 FOC-051–067](#foc-051)、[输入饱和 FOC-068–070](#foc-068)。[反例 170](Assumptions.md#stationarity-170)区分极值条件、终时局部最优和全局最优。

**[第 8.1 节 · 开发版](Chapter8Coverage.md)**　本节 31 条。按问题查阅[自由终时规划 FOC-001–007](#foc-001)、[归一化 FOC-008–022](#foc-008)和[受扰执行 FOC-023–031](#foc-023)。[变化尺度的等价判据](#foc-022)与[反例 169](Assumptions.md#free-normalization-169)配套使用。`v0.7.0` 尚不含本组接口。

**[低速阻力与鲁棒力界](Chapter7Coverage.md#speed-floor) · [v0.7.0 正式版](Release.md#v0-7-0)**　新增 [EVT-385 至 EVT-414](#speed-floor)，主库累计 1592 条。见[反例 167](Assumptions.md#speed-167)、[反例 168](Assumptions.md#rest-168)、[力界等价式](#evt-402)与[起步判据](#evt-414)。

**[扰动路径与切换层传递](Chapter7Coverage.md#gap-jump)**　[EVT-362 至 EVT-384](#gap-jump)。见[反例 166](Assumptions.md#flip-166)、[跳量判据](#evt-373)、[右侧重采样](#evt-381)和[递归可行性](#evt-383)。

**[高阶证书与共同自车](Chapter7Coverage.md#shared-ego)**　[EVT-344 至 EVT-361](#shared-ego)。见[反例 165](Assumptions.md#projection-165)、[相容性判据](#evt-347)、[真实动力学](#evt-357)与[直接成对坐标](#evt-361)。

**[第七类事件的触零重启](Chapter7Coverage.md#sign-restart)**　[EVT-330 至 EVT-343](#sign-restart)。见[反例 164](Assumptions.md#restart-164)、[选择性监测](#evt-342)和[迟滞监测](#evt-343)。

**[规范递推层与严格改善条件](Chapter7Coverage.md#highest-tower)**　[EVT-317 至 EVT-329](#highest-tower)。见[反例 163](Assumptions.md#flat-163)、[最高阶系数公式](#evt-325)、[邻域相对阶](#evt-328)和[单段安全](#evt-329)。

**[提前触发与采样间监测安全](Chapter7Coverage.md#sample-guard)**　[EVT-299 至 EVT-316](#sample-guard)。见[反例 162](Assumptions.md#late-162)、[最坏情形判据](#evt-311)、[单段安全](#evt-309)和[重启读数](#evt-316)。

**[事件 2 的时间变化界与驻留时间](Chapter7Coverage.md#rate-dwell)**　[EVT-290 至 EVT-298](#rate-dwell)。见[反例 161](Assumptions.md#rate-161)、[三类事件的共同下界](#evt-294)、[空间界与速度界](#evt-296)和[非零初值](LibraryUsage.md#rate-dwell)。

**[三种漂移更新与严格重启](Chapter7Coverage.md#drift-history)**　[EVT-277 至 EVT-289](#drift-history)。见[反例 160](Assumptions.md#drift-160)、[两种修正的等价性](#evt-278)、[累计时的严格重启判据](#evt-286)及[下游切换正例](LibraryUsage.md#drift-history)。

**[冻结最优性与原始 OCP](Chapter7Coverage.md#objective-transfer)**　[EVT-266 至 EVT-276](#objective-transfer)。见[反例 159](Assumptions.md#objective-159)、[严格反序判据](#evt-272)、[全部竞争者的最优性判据](#evt-274)与[独立下游](LibraryUsage.md#objective-transfer)。

**[模型 CLF 的沿解解释](Chapter7Coverage.md#model-clf)**　[EVT-254 至 EVT-265](#model-clf)。见[反例 158](Assumptions.md#max-norm-158)、[逐点可微条件](#evt-257)、[内积空间保持段](#evt-262)与[下游调用](LibraryUsage.md#model-clf)。

**[受限输入与边界可行性](Chapter7Coverage.md#boundary-transfer)**　[MDL-012 至 MDL-022](#boundary-transfer)。见[反例 157](Assumptions.md#restricted-cubic-157)、[改选输入](#mdl-014)和[同一指令的沿解检验](#mdl-022)。

**[ACC 换力与闭裕量](Chapter7Coverage.md#gap-margin)**　[EVT-237 至 EVT-253](#gap-margin)。见[反例 156](Assumptions.md#force-jump-156)及[600 段下游验证](LibraryUsage.md#gap-margin)。

**[事件时钟与全时执行](Chapter7Coverage.md#full-execution)**　[EVT-219 至 EVT-236](#full-execution)。见[反例 154](Assumptions.md#optimal-zeno-154)、[反例 155](Assumptions.md#fixed-escape-155)和[下游正例](LibraryUsage.md#full-execution)。

**[高阶递推一致性](Chapter7Coverage.md#high-uniform)**　[EVT-203 至 EVT-218](#high-uniform)。见[反例 153](Assumptions.md#moving-search-153)和[非零误差正例](LibraryUsage.md#high-uniform)。

**[算法 1 的严格重启](Chapter7Coverage.md#restart-program)**　[EVT-193 至 EVT-202](#restart-program)。参见[反例 152](Assumptions.md#restart-conflict-152)和[独立下游正例](LibraryUsage.md#restart-program)。

**[第 7.3 节未知动力学 ACC](Chapter7Coverage.md#acc73)**　[EVT-169 至 EVT-192](#unknown-acc)。参见[反例 151](Assumptions.md#acc-sampling-151)、[累计更新的残差](#evt-177)、[全盒可行性](#evt-186)和[有限步递归可行性](#evt-192)。[多智能体扩展](#multi-agent)保留 EVT-134 至 EVT-168。

**[单智能体多段安全与时间覆盖](Chapter7Coverage.md#multi-hold)**　[EVT-100 至 EVT-133](#multi-hold)。参见[反例 149](Assumptions.md#event-zeno-149)、[非 Zeno 条件](#evt-113)、[定理 7.1](#evt-118)、[定理 7.2](#evt-132)与[永久末段](#evt-133)。

**[第 7.2.2 节 · 定理 7.2 单段版](Chapter7Coverage.md#high-hold)**　[EVT-060 至 EVT-099](#high-hold)。参见[二阶求导](#evt-063)、[真实递推](#evt-068)、[冻结列检验](#evt-081)和[单段安全](#evt-098)。

**[第 7.2.1 节 · 定理 7.1 单段版](Chapter7Coverage.md#safety721)**　[EVT-028 至 EVT-059](#robust-hold)。可直接查阅[单段安全](#evt-051)、[备注 7.1](#evt-042)、[线性提升](#evt-036)和[单点最优的适用范围](#evt-058)。

**[第 7.2.1 节基础部分](Chapter7Coverage.md#event721)**　[EVT-001 至 EVT-027](#event-driven)。查阅[误差与一阶约束](#evt-006)、[首次触界](#evt-011)、[无后继情形](#evt-015)、[漂移修正](#evt-020)和[重置后整段误差界](#evt-027)。

**[第 7.1 节 · 模型匹配](Chapter7Coverage.md)**　该节收录 22 条。查阅[真实系统的一般输入阶](#mdl-001)、[与定义 3.1 的等价性](#mdl-005)、[假设 7.1](#mdl-006)、[逐行充要条件](#mdl-008)、[速度集合](#mdl-009)、[仿射输入像](#mdl-010)、[共同输入](#mdl-011)及[受限输入迁移](#boundary-transfer)。[反例 145](Assumptions.md#coordinate-145)说明为什么需要单独验证安全输出。

**[v0.6.0 正式版](Release.md#v0-6-0) · [定义 6.1–6.2 和定理 6.1–6.4 的条件版](Chapter6Coverage.md)**　该版本含 1156 条公开定理与引理。查阅 [PACBF 证书](#pacbf-001)、[受限域与沿解安全](#pacbf-082)、[严格保持与选权](#pacbf-017)、[目标归一化](#pacbf-033)、[辅助行与跟踪](#pacbf-042)、[逐点可行判据](#pacbf-050)、[物理安全过程投影](#pacbf-105)、[全时解存在](#dyn-027)、[PACBF 全时安全](#pacbf-107)、[持续饱和与目标切换](#pacbf-112)、[四阶跟踪](#pacbf-117)、[冻结最优解存在](#pacbf-127)、[最优反馈正则性](#racbf-079)、[执行分支覆盖](#ada-035)、[硬指令一致性](#pacbf-133)、[零斜率消元](#ada-037)、[辅助限幅与包含方向](#ada-043)、[全域冻结门槛](#racbf-087)、[严格合格域](#racbf-088)、[后继不可行](#racbf-092)、[初始余量](#racbf-093)、[RACBF 沿解软行](#racbf-074)、[RACBF 全时安全](#racbf-073)、[递归可行性](#pacbf-059)、[两种激活与首次采样](#pacbf-088)、[一步与有限步充要条件](#pacbf-093)、[真实保持段](#pacbf-095)、[保持段安全](#pacbf-061)、[时变力界](#pacbf-062)、[保持裕量与受扰安全](#pacbf-097)、[RACBF](#racbf-001)及[第 6.3.1 节的优化问题](#racbf-032)。 第 6.3.2 节见[两类方法比较](#ada-001)及[混合模型](#ada-023)。第 6.3.3 节见[受扰安全](#racbf-056)与[同增益消元](#racbf-060)及[两行联合保持](#racbf-064)。

**[v0.5.0 正式版](Release.md#v0-5-0) · [第 5 章](Chapter5Coverage.md)**　该版共 883 条公开定理与引理。相对 `v0.4.0` 新增 304 条。[最终复审修订](Chapter5Remediation.md#final-review)补充了适用条件，保留 `9a9d00c` 的 Lean 声明及编号历史。P3-02 澄清[给定试验的评分](#learn-038)，新增[首次下标](#learn-261)、[合法前缀](#learn-263)、[离线验收](#learn-265)及[固定罚权比较](#learn-269)。P2-10 新增[制动时机与位移损失](#sd-046)、[严格落后的判据](#sd-050)和[损失上界](#sd-052)。P2-09 新增[单行最大值](#con-036)、[联合最大最小值](#con-037)、[冲突区间](#con-041)与[制动界判据](#con-043)。P2-08 新增[学习行判据](#learn-245)、[最优窗口](#learn-253)、[选解相容](#learn-255)与[反馈批次](#learn-260)。P2-07 新增[两轮首停](#learn-232)、[样本保证](#learn-237)、[有限覆盖](#learn-240)及[稠密推广](#learn-242)。P2-06 新增[物理行编码](#ocp-035)、[剩余时长](#feas-124)、[分段速度匹配](#feas-128)及[共同重启](#feas-131)。P2-05 新增[特征闭包判据](#learn-226)、[全域闭性](#learn-227)、[相对闭性](#learn-228)及[正则分类的必要条件](#learn-231)。P2-04 新增[域内解存在性](#feas-120)、[实际重启](#learn-218)与[闭段拼接](#learn-219)。P2-03 新增[幂增益光滑性](#learn-205)、[递推阶数](#learn-206)和[实际导数解释](#learn-216)。P2-02 新增[回放诊断](#learn-179)、[回退门槛](#learn-186)和[算法 1 严格运行](#learn-193)。P2-01 新增[网格评分](#learn-172)、[横截事件导数](#learn-175)和[精确方向最优化的条件](#learn-169)。P1-04 新增[已执行窗口的安全证书](#learn-159)与[多步执行的存在性](#learn-163)。P1-03 新增[两种失败率的精确界](#learn-145)、[停止保证](#learn-149)和[模型存在条件](#learn-153)。P1-02 新增[单步判定充要条件](#learn-135)、[失效条件](#learn-136)和[负记录判据](#learn-138)。第 5 章 P1-01 新增[选解规则与回放证据](#learn-117)、[记录唯一性](#learn-121)、[存在性](#learn-126)及[正负判据](#learn-128)。另有[复合障碍](#learn-106)、[完整保持窗口](#learn-108)、[学习行保留](#learn-110)、[静止陷阱与进展条件](#learn-113)。另见[增广可行性](#learn-074)、[反馈训练](#learn-082)、[实际求解标签](#learn-092)、[泛化与迁移](#learn-097)。前序工作包括[状态标签](#learn-042)、[定义 5.2](#learn-054)、[式 (5.21)](#learn-062)及[定理 5.1 条件版](#learn-067)。第 5.1 节对应 LEARN-001–041。可从[首次激活](#learn-012)、[分类结果转移](#learn-019)、[有限搜索](#learn-034)和[返回轨迹安全](#learn-041)查起。

**版本范围**　[`v0.7.0`](Release.md#v0-7-0) 保留 [`v0.6.0` 的 1156 个编号](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.6.0/docs/TheoremIndex.md)及原类型指纹，新增 436 条公开定理与引理（MDL 22 条、EVT 414 条）。按标签复用时可核对[发布快照](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.7.0/docs/TheoremIndex.md)和[下游引用方法](LibraryUsage.md#public-dependency)。

[`v0.6.0`](Release.md#v0-6-0) 保留 [`v0.5.0` 的 883 个编号](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.5.0/docs/TheoremIndex.md)及原类型指纹，新增 273 条公开定理与引理。其中 PACBF 133 条、RACBF 93 条、ADA 44 条、DYN 3 条。按正式标签使用时可查阅[发布快照](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/blob/v0.6.0/docs/TheoremIndex.md)及[下游引用方法](LibraryUsage.md#public-dependency)。

**按第 3 章原书编号反查**　[公式](Chapter3Coverage.md#formulas) · [定义](Chapter3Coverage.md#definitions) · [三条定理](Chapter3Coverage.md#theorems) · [式 (3.19) 的量词](Chapter3Coverage.md#quantifiers) · [例与注记](Chapter3Coverage.md#examples) · [无编号主张](Chapter3Coverage.md#applications) · [图示](Chapter3Coverage.md#figures) · [反例](Chapter3Coverage.md#limits)。相关条目的“来源”栏可直接返回对应行。

**第 4 章 · [v0.4.0 正式版本](Release.md#v0-4-0)**　以 `v0.3.0` 为基线，[第 4.1 节](Chapter4Coverage.md#penalty)新增 28 条，[第 4.2 节引言和第 4.2.1 节](Chapter4Coverage.md#first-order)新增 33 条，[第 4.2.2 节一般理论](Chapter4Coverage.md#high-order)新增 30 条，[例 4.4](Chapter4Coverage.md#acc-example44)新增 5 条，[第 4.3 节](Chapter4Coverage.md#acc-optimum)新增 5 条，[第 4 章 P1-01](Chapter4Remediation.md#p1-01)新增 4 条，[P1-02](Chapter4Remediation.md#p1-02)新增 4 条，[P1-03](Chapter4Remediation.md#p1-03)新增 1 条，[P2-01](Chapter4Remediation.md#p2-01)新增 15 条，[P2-02](Chapter4Remediation.md#p2-02)新增 9 条，[P2-03](Chapter4Remediation.md#p2-03)新增 12 条，[P2-04](Chapter4Remediation.md#p2-04)新增 11 条，[P2-05](Chapter4Remediation.md#p2-05)新增 10 条，[P2-06](Chapter4Remediation.md#p2-06)新增 6 条，[P2-07](Chapter4Remediation.md#p2-07)新增 6 条，[P2-08](Chapter4Remediation.md#p2-08)新增 4 条，[P2-09](Chapter4Remediation.md#p2-09)新增 9 条，[P3-01](Chapter4Remediation.md#p3-01)新增 5 条，合计新增 197 条，主库共 579 条。新增编号已按[历史记录](TheoremHistory.tsv)独立核对[本章覆盖表](Chapter4Coverage.md)。可按[正式标签](LibraryUsage.md#public-dependency)引用。

| 想证明什么 | 选用哪条结果 |
| --- | --- |
| 罚权取零或切换时如何保持非负？ | [单层比较](#pacbf-001) · [逐层倒推](#pacbf-002) · [辅助解保持](#pacbf-008) |
| 如何检查 PACBF 的展开式和控制量词？ | [余项与输入行](#pacbf-003) · [末层权重](#pacbf-004) · [最大值](#pacbf-006) · [全称量词](#pacbf-013) |
| 定理 6.1 在哪些条件下可用？ | [闭段安全](#pacbf-011) · [全时解](#pacbf-012) · [原状态投影](#pacbf-014) · [展开行](#pacbf-016) |
| 什么时候需要严格安全和连续选权？ | [严格保持](#pacbf-031) · [定理 6.2 的轨迹等价式](#pacbf-032) · [选权上界](#pacbf-022) |
| 如何建立 (6.22) 并保留 (6.21) 的最优解？ | [辅助行](#pacbf-043) · [误差导数](#pacbf-046) · [权重补偿](#pacbf-038) · [积分最优性](#pacbf-041) |
| 起点合格且 QP 有最优解，下一次求解是否必然可行？ | [余量导数](#racbf-089) · [失效](#racbf-092) · [充分余量](#racbf-093) · [反例 144](Assumptions.md#racbf-144) · [独立下游](LibraryUsage.md#racbf-exit) |
| 双链低层均合格能否保证每个状态的冻结 QP 可行？ | [最小余量](#racbf-085) · [充要条件](#racbf-087) · [严格域](#racbf-088) · [反例 143](Assumptions.md#racbf-143) · [独立下游](LibraryUsage.md#racbf-threshold) |
| 高阶边界上，限制末罚权和限制辅助输入效果相同吗？ | [末权消元](#ada-037) · [受限投影](#ada-042) · [包含判据](#ada-043) · [完整覆盖](#ada-044) · [反例 142](Assumptions.md#adaptive-142) |
| 端点递归如何保证所有扰动下的真实执行？ | [分支条件](#ada-033) · [覆盖](#ada-035) · [策略选择](#ada-036) · [反例 140](Assumptions.md#pacbf-140) |
| 只用物理力重建决策时如何检查辅助指令？ | [硬指令判据](#pacbf-128) · [鲁棒策略](#pacbf-132) · [反例 141](Assumptions.md#pacbf-141) · [独立下游](LibraryUsage.md#execution) |
| RACBF-QP 每点唯一，能否得到局部 Lipschitz 反馈？ | [反例 139](Assumptions.md#racbf-139) · [唯一投影解](#racbf-077) · [正则性条件](#racbf-079) · [独立下游](LibraryUsage.md#racbf-feedback) |
| 可行的 PACBF 程序一定有最优解吗？ | [负通道反例](Assumptions.md#pacbf-138) · [无下界](#pacbf-122) · [可行域闭性](#pacbf-124) · [正权紧性](#pacbf-125) · [零权截面](#pacbf-126) · [实取定理](#pacbf-127) |
| 代数软行何时能控制误差和内部状态？ | [PACBF 沿解求导](#pacbf-114) · [RACBF 沿解求导](#racbf-074) · [误差衰减](#pacbf-115) · [四阶展开](#pacbf-116) · [内部收敛](#pacbf-117) · [正规形](#pacbf-118) |
| 持续饱和能否保证调小目标后仍然可行？ | [最优后继](#pacbf-108) · [共同域](#pacbf-109) · [后继包含](#pacbf-110) · [强制输入](#pacbf-111) · [任意切换](#pacbf-112) · [两个固定目标](#pacbf-113) · [反例 135](Assumptions.md#pacbf-135) |
| 自适应反馈能否从指定状态一直安全执行？ | [有限窗延拓](#dyn-027) · [线性增长](#dyn-028) · [紧集保持](#dyn-029) · [PACBF](#pacbf-106) · [RACBF](#racbf-072) · [有限时间逃逸](Assumptions.md#racbf-134) |
| 给定 PACBF 增广过程，如何证明原问题全段安全？ | [联合解](#pacbf-102) · [实际输入](#pacbf-103) · [双链安全](#pacbf-104) · [物理投影](#pacbf-105) |
| 当前 PACBF-QP 能否求解，下一步能否继续？ | [可行判据](#pacbf-050) · [取到最优解](#pacbf-052) · [递归可行](#pacbf-059) · [保持段端点](#pacbf-061) · [反例 122](Assumptions.md#pacbf-122) |
| ACC 在制动力下降或出现扰动后还能保持安全吗？ | [整段力界](#pacbf-066) · [有限时间恢复](#pacbf-070) · [鲁棒安全](#pacbf-077) · [多步策略](#pacbf-080) · [反例 124](Assumptions.md#pacbf-124) |
| 目标更小或存在扰动时需要核验什么？ | [固定状态换目标](#pacbf-051) · [激活比较](#pacbf-058) · [最坏余量](#pacbf-053) · [反例 123](Assumptions.md#pacbf-123) |
| ACC 换力后能否继续执行？ | [窗口非空](#evt-239) · [累计更新](#evt-247) · [重启与保持](#evt-251) · [逐步可行性](#evt-252) |
| 何时能排除 Zeno 并保证全时执行？ | [时钟判据](#evt-219) · [从局部后继构造](#evt-228) · [一阶首次触界](#evt-232) · [高阶拼接](#evt-234) |
| 高阶低层递推能否统一验证？ | [消项判据](#evt-206) · [固定搜索域](#evt-212) · [共同界存在](#evt-213) · [单段安全](#evt-218) |
| 冻结最优指令能在同步后安全起步吗？ | [反例 152](Assumptions.md#restart-conflict-152) · [严格重启判据](#evt-197) · [最优解存在](#evt-198) · [单段安全](#evt-202) |
| 采样点都安全，车距还会越界吗？ | [反例 151](Assumptions.md#acc-sampling-151) · [五通道裕量](#evt-189) · [单段安全](#evt-190) · [递归可行性](#evt-192) |
| 系数变号一定有首次触发时刻吗？ | [反例 150](Assumptions.md#sign-150) · [非零起步与触零](#evt-136) · [严格异号](#evt-138) · [七类事件](#evt-158) |
| 多邻居能共用同一决策吗？ | [共同搜索样本](#evt-141) · [向量决策](#evt-146) · [标量判据](#evt-149) |
| 邻居提前触发如何传递安全？ | [截断](#evt-150) · [时间覆盖](#evt-161) · [一阶](#evt-165) · [高阶](#evt-166) · [同一自车](#evt-168) |
| 每段严格起步就能排除 Zeno 吗？ | [反例 149](Assumptions.md#event-zeno-149) · [时间覆盖充要条件](#evt-110) · [一阶](#evt-113)和[高阶](#evt-114)可变裕量 |
| 换指令后如何保证单智能体连续多段安全？ | [高阶重启](#evt-124) · [低层衔接](#evt-122) · [一阶多段](#evt-118) · [高阶活动段](#evt-131) · [高阶多段](#evt-132) |
| 如果最后不再触发怎么办？ | [一阶永久保持](#evt-116) · [一阶有限事件](#evt-119) · [高阶永久保持](#evt-128) · [高阶有限事件](#evt-133) |
| 两侧输出同阶就能在混合评价点消项吗？ | [反例 148](Assumptions.md#mixed-evaluation-148) · [低层一致性](#evt-066) · [实际输入列](#evt-080) |
| 如何从高阶鲁棒行证明区间安全？ | [监测](#evt-071) · [极值](#evt-079) · [点态取优](#evt-093) · [边界延续](#evt-094) · [首次触界](#evt-098) · [无触界](#evt-099) |
| 定理 7.1 在什么条件下成立？ | [速差内点](#evt-046) · [避免预设整段安全](#evt-047) · [首次分量触界](#evt-051) · [无触发](#evt-052) · [反例 147](Assumptions.md#robust-trigger-147) |
| 如何处理未知输入符号和极值保守性？ | [消去符号分支](#evt-036) · [共同极小点](#evt-042) · [最优解投影](#evt-056) |
| 真实状态误差如何进入一阶 CBF？ | [重建输出](#evt-002) · [实际误差导数](#evt-004) · [不等式等价](#evt-006) |
| 何时需要重新求解？ | [首次触界](#evt-012) · [为何不能等到整组同时触界](Assumptions.md#vector-trigger-146) · [事件不存在时](#evt-015) |
| 如何避免新控制导致初始速差越界？ | [充要条件](#evt-020) · [全部新输入](#evt-022) · [单段验证](#evt-027) |
| 定理 6.4 可以保证什么？ | [联合执行](#racbf-001) · [原交集](#racbf-013) · [双链保持](#racbf-014) · [物理安全](#racbf-016) · [反例 125](Assumptions.md#racbf-125) |
| 如何消去松弛变量的辅助控制？ | [输入系数](#racbf-018) · [精确区间](#racbf-020) · [物理投影](#racbf-022) · [最优值实取](#racbf-023) |
| RACBF-QP 在当前点有解吗？ | [真实误差导数](#racbf-026) · [CLF 退化](#racbf-028) · [投影](#racbf-035) · [QP 判据](#racbf-040) · [实取](#racbf-042) · [唯一性](#racbf-043) |
| 逐点最优可以延续多久？ | [保持段安全](#racbf-046) · [有限步保证](#racbf-047) · [反例 126](Assumptions.md#racbf-126) |
| 如何给扰动预留安全距离？ | [观测误差](#racbf-048) · [逐层损失](#racbf-052) · [物理安全](#racbf-053) |
| 哪种方法接受更多输入或轨迹？ | [逐点投影](#ada-004) · [有限时域](#ada-013) · [统一有界罚权](#ada-011) · [反例 127](Assumptions.md#adaptive-127) |
| 递归保证能否迁移？ | [成功分支](#ada-015) · [所有最优执行](#ada-016) · [PACBF](#ada-017) · [RACBF](#ada-018) |
| 变量较少是否等于计算较快？ | [维数](#ada-020) · [成本模型](#ada-021) · [额外开销](#ada-022) |
| 车辆保持安全时，RACBF-QP 是否总有解？ | [反例 128](Assumptions.md#racbf-128) · [制动界](#racbf-059) · [严格包含](#racbf-063) · [300 步反馈](Chapter6Coverage.md#execution633) |
| 混合约束能否放宽限制？ | [零间隙](#ada-026) · [有界罚权](#ada-028) · [安全](#ada-029) · [严格正性](#ada-030) |
| 采样评分能否证明最优求解或真实执行？ | [原始判据](#learn-038) · [反例 116](Assumptions.md#score-116) · [执行见证](#learn-263) · [改变罚权](#learn-266) |
| 表 5.1 的准确率能否预测优化优势？表 5.3 如何换算失败数？ | [反例 117](Assumptions.md#table-117) · [统一深度的调用界](#learn-140) · [统计口径与条件界](Chapter5Coverage.md#failure-counts)。表值推论在测试层。 |
| 两种控制都通过 60 步判定，进展差多少？ | [反例 115](Assumptions.md#cap-115) · [位移损失](#sd-046) · [保持巡航](#sd-049) · [加速度能量](#sd-051) |
| 两个障碍分别有解，为什么同一个机器人却无解？ | [反例 114](Assumptions.md#pair-114) · [共同输入](#con-035) · [分别可行](#con-039) · [联合可行](#con-040) · [冲突判据](#con-041) |
| 障碍换位置后，式 (5.22) 仍给出相同的最优解与回放吗？ | [反例 113](Assumptions.md#translated-113) · [决策判据](#learn-245) · [最优性](#learn-251) · [反馈标签](#learn-257) |
| 反馈训练已经停止，未抽到的状态也能通过增广 QP 吗？ | [反例 112](Assumptions.md#feedback-112) · [停止范围](#learn-238) · [共同输入余量](#learn-239) · [闭性](#learn-241) |
| 多个障碍能否共用一条计划并随时重启？ | [反例 111](Assumptions.md#joint-111) · [联合起点](#feas-130) · [重启量词](#feas-125) · [实际运行](#feas-126) |
| 精确标签是否能用连续函数实现 | [反例 110](Assumptions.md#half-open-110) · [可分性 LEARN-043](#learn-043) · [特征闭包 LEARN-226](#learn-226) · [恒等特征 LEARN-227](#learn-227) · [受限比较域 LEARN-228](#learn-228) |
| 定理 5.1 何时给出实际可执行轨迹 | [反例 109](Assumptions.md#escape-109) · [域内解 FEAS-120](#feas-120) · [重启 FEAS-121](#feas-121) · [直接调用 LEARN-218](#learn-218) · [从局部构造 LEARN-219](#learn-219) |
| 合法幂次能否保证高阶导数存在？ | [反例 108](Assumptions.md#power-108) · [光滑性 LEARN-203](#learn-203) · [沿轨迹 LEARN-209](#learn-209) · [实际末行 LEARN-213](#learn-213) |
| 何时跳过、停止或回退？ | [反例 107](Assumptions.md#priority-107) · [跳过 LEARN-195](#learn-195) · [停止 LEARN-194](#learn-194) · [回退 LEARN-186](#learn-186) · [返回值 LEARN-199](#learn-199) |
| 首次激活评分能直接求导吗？ | [反例 106](Assumptions.md#score-106) · [局部实现 LEARN-168](#learn-168) · [网格 LEARN-172](#learn-172) · [连续首触 LEARN-175](#learn-175) |
| 增广 QP 当前有最优解，下一步会怎样？ | [反例 105](Assumptions.md#hold-105) · [后继判据 LEARN-158](#learn-158) · [任意窗口 LEARN-161](#learn-161) · [存在性 LEARN-163](#learn-163) |
| 不可行率达标能保证样本失败率达标吗？ | [比率换算 LEARN-145](#learn-145) · [固定阈值 LEARN-149](#learn-149) · [精确阈值 LEARN-150](#learn-150) · [反例 104](Assumptions.md#rate-104) |
| 规则障碍只查一次就够吗？ | [采样规则 LEARN-131](#learn-131) · [可靠性 LEARN-135](#learn-135) · [首步通过点检验 LEARN-137](#learn-137) · [反例 103](Assumptions.md#depth-103) |
| 同一初态能得到相反的标签吗？ | [固定选解 LEARN-119](#learn-119) · [同批记录 LEARN-124](#learn-124) · [存在唯一 LEARN-127](#learn-127) · [反例 102](Assumptions.md#choice-102) |
| 60 次 QP 成功能保证到达目标吗？ | [窗口与标签 LEARN-111](#learn-111) · [静止陷阱 LEARN-115](#learn-115) · [进展条件 LEARN-116](#learn-116) · [反例 100](Assumptions.md#stationary-100) |
| 分类正确能保证加入学习行后仍可行吗？ | [共同输入 LEARN-074](#learn-074) · [最小值相等 LEARN-080](#learn-080) · [模型替换 LEARN-096](#learn-096) · [反例 92](Assumptions.md#augmented-92) |
| 何时能停止训练或迁移分类器？ | [停止 LEARN-091](#learn-091) · [有限覆盖 LEARN-100](#learn-100) · [同类障碍 LEARN-105](#learn-105) |
| 如何从分类器证明可行性？ | [单项标签转移 LEARN-059](#learn-059) · [给定解 LEARN-065](#learn-065) · [全域 LEARN-067](#learn-067) · [固定时长 OCP LEARN-069](#learn-069) · [反例 90](Assumptions.md#ocp-90) |
| 分类器接受或求解 LP 能否保证 SP1 可行？ | [充要条件 LEARN-019](#learn-019) · [覆盖 LEARN-021](#learn-021) · [连续搜索 LEARN-037](#learn-037) · [反例 82](Assumptions.md#fit-82) |
| 搜索返回的参数可否直接执行？ | [两分支复核 LEARN-034](#learn-034) · [在线执行 LEARN-040](#learn-040) · [安全 LEARN-041](#learn-041) · [反例 83](Assumptions.md#retry-83) |
| 有限时域内哪些采样点还需验证后继 QP？ | [下一段 FEAS-115](#feas-115) · [终点 FEAS-116](#feas-116) · [带时钟的状态 FEAS-117](#feas-117) · [固定转移 FEAS-118](#feas-118) · [迭代 FEAS-119](#feas-119) · [两秒与四秒](Chapter4Coverage.md#finite-horizon) |
| 固定状态下的目标移项能否用于整段最优性？ | [固定状态 OCP-026](#ocp-026) · [两条轨迹 OCP-027](#ocp-027) · [等积分 OCP-028](#ocp-028) · [精确条件 OCP-029](#ocp-029) · [逐时刻支配 OCP-030](#ocp-030) |
| 如何证明平方积分为零或严格为正？ | [可积性 OCP-031](#ocp-031) · [非负性 OCP-032](#ocp-032) · [零值 OCP-033](#ocp-033) · [严格正性 OCP-034](#ocp-034) · [反例 81](Assumptions.md#acc-cost-81) |
| 保持一个采样周期需要预留多少净间距？ | [速度 SD-041](#sd-041) · [间距 SD-042](#sd-042) · [充分条件 SD-043](#sd-043) · [全轨迹充要条件 SD-044](#sd-044) · [反例 80](Assumptions.md#stopping-hold-80) |
| 速度上限允许目标值，采样最优控制能否达到？ | [单步 SD-035](#sd-035) · [误差换算 SD-036](#sd-036) · [累加 SD-037](#sd-037) · [任意时刻 SD-038](#sd-038) · [闭区间 SD-039](#sd-039) · [容差 SD-040](#sd-040) · [反例 79](Assumptions.md#optimal-target-79) |
| 全域一阶能否保证全域 CBF，如何限制状态域 | [限制 CBF-014](#cbf-014) · [缩域 CBF-015](#cbf-015) · [全空间 CBF-016](#cbf-016) · [见证 CBF-017](#cbf-017) · [边界 CBF-018](#cbf-018) · [排除 CBF-019](#cbf-019) · [例 4.4 与反例 77、78](Chapter4Coverage.md#acc-certificate) |
| 式 (4.27) 的直接约束何时缩小可行域 | [严格保守 FEAS-107](#feas-107) · [控制区间 FEAS-108](#feas-108) · [非空 FEAS-109](#feas-109) · [逐点 FEAS-111](#feas-111) · [整段 FEAS-112](#feas-112) · [反例 76](Assumptions.md#direct-residual-76) |
| 只检查切换前的控制，终点是否还有可行输入 | [左极限 CBF-012](#cbf-012) · [比较 CBF-013](#cbf-013) · [高阶见证 FEAS-099](#feas-099) · [行值 FEAS-101](#feas-101) · [候选 FEAS-104](#feas-104) · [实际保持 SD-034](#sd-034) · [反例 75](Assumptions.md#endpoint-switch-75) |
| 怎样确认端点证书对应实际保持段 | [常输入唯一性 DYN-024](#dyn-024) · [沿段 FEAS-091](#feas-091) · [忘掉执行数据 FEAS-095](#feas-095) · [恢复条件 FEAS-097](#feas-097) · [拼接 SD-032](#sd-032) · [反例 74](Assumptions.md#rotation-hold-74) |
| 系数变号时怎样保持可行性 | [合法见证 FEAS-082](#feas-082) · [精确裕度 FEAS-085](#feas-085) · [逐点判据 FEAS-087](#feas-087) · [一阶 FEAS-089](#feas-089) · [高阶 FEAS-090](#feas-090) · [反例 63](Assumptions.md#symmetric-63) · [初值反例 73](Assumptions.md#lower-initial-73) |
| 域内同值能否替换候选函数 | [空域 FEAS-067](#feas-067) · [局部分支 FEAS-070](#feas-070) · [行相等判据 FEAS-074](#feas-074) · [边界 FEAS-078](#feas-078) · [切向 FEAS-079](#feas-079) · [延拓替换 FEAS-081](#feas-081) · [反例 72](Assumptions.md#candidate-extension-72) |
| 如何把逐次最优决策接成完整执行 | [采样执行构造 SD-029](#sd-029) · [五组 ACC 增益](Chapter4Coverage.md#optimal-holds) · [反例 71](Assumptions.md#hold-conservative-71) |
| 每个状态都有共同输入，能否保证整段可行 | [删行 FEAS-063](#feas-063) · [存在性 FEAS-064](#feas-064) · [冗余行 FEAS-065](#feas-065) · [共同反馈 FEAS-066](#feas-066) · [反例 70](Assumptions.md#candidate-escape-70) |
| 代数残差何时等于实际轨迹上两条障碍行的裕度差 | [证书 FEAS-059](#feas-059) · [沿解 FEAS-060](#feas-060) · [安全 FEAS-061](#feas-061) · [残差行 FEAS-062](#feas-062) · [反例 69](Assumptions.md#candidate-kink-69) |
| 当前 QP 可行，保持到下一时刻还可行吗 | [一步 FEAS-001](#feas-001) · [迭代 FEAS-002](#feas-002) · [保持段 FEAS-020](#feas-020) |
| 如何检查单行冲突与符号变化 | [共同输入 CON-024](#con-024) · [引理 4.1 FEAS-004](#feas-004) · [对称盒 CON-033](#con-033) |
| 定理 4.2 能从逐点可行推出轨迹可行吗 | [沿解 FEAS-010](#feas-010) · [增广问题 FEAS-021](#feas-021) · [共同反馈 FEAS-022](#feas-022) |
| 定理 4.3 应该执行哪个控制 | [残差 FEAS-009](#feas-009) · [共同输入 FEAS-014](#feas-014) · [固定顶点 FEAS-016](#feas-016) · [式 (4.17) FEAS-023](#feas-023) |
| 高阶约束何时可行，新障碍一定是一阶吗 | [末行 FEAS-024](#feas-024) · [裕度 FEAS-028](#feas-028) · [线性增益 FEAS-034](#feas-034) · [反例 64](Assumptions.md#high-degree-64) |
| 定理 4.4、4.5 如何得到一条可行轨迹 | [辅助行 FEAS-035](#feas-035) · [固定控制 FEAS-040](#feas-040) · [共同反馈 FEAS-052](#feas-052) · [反例 65](Assumptions.md#high-candidate-65) |
| 式 (4.27) 和多行约束如何使用 | [轨迹 FEAS-042](#feas-042) · [多行 FEAS-046](#feas-046) · [QP FEAS-048](#feas-048) · [后继 FEAS-051](#feas-051) |
| 例 4.4 的速度界何时足够 | [保守下界 FEAS-054](#feas-054) · [联合判据 FEAS-056](#feas-056) · [制动构造 FEAS-058](#feas-058) · [反例 66](Assumptions.md#case-66) |
| 式 (4.36) 的松弛 QP 何时有唯一解 | [可行集凸性 OPT-016](#opt-016) · [罚权必要性 OPT-017](#opt-017) · [三行表示 OPT-018](#opt-018) · [存在 OPT-019](#opt-019) · [唯一 OPT-020](#opt-020) |
| 定理 4.1 和推论 4.1 能否用非负罚权实现 | [全局比较 PEN-012](#pen-012) · [零输入 PEN-013](#pen-013) · [零权与证书 PEN-003](#pen-003) |
| 小正罚权何时足够，如何保留指定初值 | [紧域 PEN-016](#pen-016) · [损失界 PEN-017](#pen-017) · [二阶 PEN-020](#pen-020) · [反例 58、59](Assumptions.md#penalty-58) |
| 如何计算单条 HOCBF 行的最大裕度 | [输入盒 CON-022](#con-022) · [紧输入 HQP-024](#hqp-024) · [顶点判据 HQP-025](#hqp-025) |
| 物理输入有界能否保证完整辅助状态有界 | [双侧约束 IHOCBF-034](#ihocbf-034) · [连续重构 IHOCBF-039](#ihocbf-039) · [次水平集 DYN-022](#dyn-022) · [反例五十一](Assumptions.md#unbounded-51) |
| 式 (3.7) 在每条解上都成立，仍然可能越界吗 | [全称条件 HOCBF-038](#hocbf-038) · [定位两行分歧 HOCBF-039](#hocbf-039) · [反例五十](Assumptions.md#all-solutions-50) |
| 已有解安全能否保证持续运行 | [同初值安全解 INV-025](#inv-025) · [终点延拓 DYN-016](#dyn-016) · [统一 Lipschitz 条件 DYN-018](#dyn-018) · [反例四十九](Assumptions.md#finite-escape-49) |
| 如何建立高阶逐点 QP | [软行 HQP-004](#hqp-004) · [HOCBF HQP-005](#hqp-005) · [iHOCBF HQP-008](#hqp-008) · [输入重构 HQP-010](#hqp-010) |
| 标量跟踪 QP 能否直接写出解 | [区间投影 OPT-014](#opt-014) · [正罚权下的唯一决策 OPT-015](#opt-015) · [连续与采样反例 54](Assumptions.md#held-comparison-54) |
| 机器人段能量最优时，保持的决策能一直满足硬约束吗 | [反例 45 的代价对照](Assumptions.md#robot-objective) · [反例 55 的保持段核验](Chapter3Coverage.md#robot-effort-55) · [直行可行区间](../Tests/Counterexamples/RobotEffortFeasibility.lean#L72) |
| 哪些条件保证机器人始终直行且无法安全到达目标 | [普通模型](../Examples/RobotSampled.lean#L125) · [增广模型](../Examples/RobotSampled.lean#L135) · [打破对称的正例](../Tests/RobotTurn.lean#L52) · [条件与范围](Chapter3Coverage.md#robot-symmetry) |
| 何时是有限二次规划及何时有唯一解 | [有限行 HQP-013](#hqp-013) · [存在 HQP-017](#hqp-017) · [严格凸 HQP-020](#hqp-020) · [唯一 HQP-021](#hqp-021) |
| 如何从高阶交集得到输出安全 | [正阶 HOCBF-041](#hocbf-041) · [整段 HOCBF-042](#hocbf-042) · [半轴 HOCBF-043](#hocbf-043) · [零阶反例](Assumptions.md#zero-order-52) |
| 某个时刻确实有控制在执行吗 | [唯一活动段 SD-026](#sd-026) · [延拓无关性 SD-028](#sd-028) · [切换点 HSD-013](#hsd-013) · [带覆盖投影 HSD-014](#hsd-014) |
| 如何从采样点保证全段安全 | [下降界 HSD-001](#hsd-001) · [普通链 HSD-007](#hsd-007) · [增广链 HSD-010](#hsd-010) · [原输入 HSD-011](#hsd-011) |
| 如何确定每个输入的阶数 | [方向判据 RD-014](#rd-014) · [单通道沿解 RD-019](#rd-019) · [最小阶 RD-022](#rd-022) · [辅助阶 RD-024](#rd-024) |
| 没有通道时，哪些结论仍然成立 | [空族 RD-025](#rd-025) · [区域非空 RD-026](#rd-026) · [已取到的阶为正 RD-027](#rd-027) · [直达最大阶 IHOCBF-042](#ihocbf-042) |
| 如何把原系统和辅助系统合并 | [增广方程 DYN-008](#dyn-008) · [输入重构 DYN-011](#dyn-011) · [非仿射扩展 DYN-012](#dyn-012) |
| 原输入的上下界如何保持 | [一阶 IHOCBF-002](#ihocbf-002) · [高阶 IHOCBF-004](#ihocbf-004) · [反例四十二](Assumptions.md#ihocbf-box) |
| 如何构造定义 3.5 的证书 | [控制分解 IHOCBF-006](#ihocbf-006) · [实际选择 IHOCBF-007](#ihocbf-007) · [紧域取值 IHOCBF-008](#ihocbf-008) |
| 每个指定直达通道都还起作用吗 | [逐列相对阶 IHOCBF-017](#ihocbf-017) · [递推行 IHOCBF-018](#ihocbf-018) · [域内变化 IHOCBF-020](#ihocbf-020) · [反例四十七](Assumptions.md#dropped-direct-channel) |
| 原漂移的二阶直达系数何时准确 | [系数差 IHOCBF-023](#ihocbf-023) · [域上判据 IHOCBF-025](#ihocbf-025) · [比较值 IHOCBF-027](#ihocbf-027) · [余项 IHOCBF-028](#ihocbf-028) · [反例四十八](Assumptions.md#case-48) |
| 定理 3.3 对哪些解成立 | [主交集 IHOCBF-010](#ihocbf-010) · [联合不变性 IHOCBF-012](#ihocbf-012) · [投影 IHOCBF-013](#ihocbf-013) · [原系统 IHOCBF-014](#ihocbf-014) |
| <a id="integral-witnesses"></a>如何在具体系统中调用这三条定理 | [紧域取值 IHOCBF-008](#ihocbf-008) · [全体原解提升 IHOCBF-014](#ihocbf-014) · [分段方程 HSD-008](#hsd-008) · [库内实例](Assumptions.md#integral-witnesses) · [独立下游](LibraryUsage.md#integral-demo) |
| ACC 的二次增益如何保号 | [有限区间 FND-014](#fnd-014) · [全局界 FND-015](#fnd-015) · [负值侧 FND-016](#fnd-016) · [比较引理 FND-017](#fnd-017) |
| 有界加速度与 HOCBF 能否同时满足 | [联合可行 CON-016](#con-016) · [输入区间 CON-017](#con-017) · [上确界 CON-018](#con-018) · [ACC 参数与两个反例](Assumptions.md#acc-feasibility) |
| <a id="acc-speed"></a>ACC 如何同时保证车距和严格正速度 | [比较 FND-006](#fnd-006) · [速度下界](../Examples/ACCSpeed.lean#L37) · [联合可行性](../Examples/ACCSpeedFeasibility.lean#L62) · [正例与调用](LibraryUsage.md#acc-speed) · [反例 56](Assumptions.md#acc-speed-56) |
| 缺少全交集证书时，怎样验证已有解 | [逐层比较 HOCBF-035](#hocbf-035) · [负值保号 HOCBF-036](#hocbf-036) · [二次增益 HOCBF-037](#hocbf-037) · [ACC 显式轨迹](../Tests/ACCTrajectory.lean#L117) |
| 定理 3.2 如何证明，原式何时失效 | [沿解 HOCBF-030](#hocbf-030) · [反馈 HOCBF-031](#hocbf-031) · [充要条件 HOCBF-032](#hocbf-032) · [比较修正 HOCBF-033](#hocbf-033) · [自治 HOCBF-034](#hocbf-034) · [反例三十七](Assumptions.md#hocbf-exit) |
| 式 (3.6) 有哪些时间混合项 | [一阶展开 HOCBF-009](#hocbf-009) · [二阶展开 HOCBF-010](#hocbf-010) · [一阶一致 HOCBF-011](#hocbf-011) · [混合项 HOCBF-012](#hocbf-012) |
| 式 (3.8)–(3.9) 和第 2 章如何复用 | [线性增益 HOCBF-013](#hocbf-013) · [自治递推 HOCBF-014](#hocbf-014) · [自治化简 HOCBF-015](#hocbf-015) · [逐项展开 HOCBF-016](#hocbf-016) · [值相等 HOCBF-017](#hocbf-017) · [一阶值 HOCBF-023](#hocbf-023) · [输入集 HOCBF-024](#hocbf-024) · [证书 HOCBF-025](#hocbf-025) |
| 如何检验式 (3.7) 与实际输入 | [印刷判据 HOCBF-018](#hocbf-018) · [上确界 HOCBF-019](#hocbf-019) · [紧集取到 HOCBF-020](#hocbf-020) · [两集合相等 HOCBF-021](#hocbf-021) · [证书传递 HOCBF-022](#hocbf-022) · [反例三十八](Assumptions.md#hocbf-unattained) |
| 递推版 HOCBF 如何构造 | [起点 HOCBF-001](#hocbf-001) · [递推 HOCBF-002](#hocbf-002) · [交集 HOCBF-003](#hocbf-003) · [控制 HOCBF-004](#hocbf-004) · [末行 HOCBF-005](#hocbf-005) · [证书 HOCBF-006](#hocbf-006) · [紧集取到 HOCBF-007](#hocbf-007) · [低阶修正 HOCBF-008](#hocbf-008) |
| 从导数到有限区间安全性 | [沿解导数 HOCBF-026](#hocbf-026) · [消去输入 HOCBF-027](#hocbf-027) · [末级 HOCBF-028](#hocbf-028) · [闭区间 HOCBF-029](#hocbf-029) |
| 时变相对阶如何验证 | [全导数 TDR-001](#tdr-001) · [零次 TDR-002](#tdr-002) · [递推 TDR-003](#tdr-003) · [自治迭代 TDR-004](#tdr-004) · [定义 3.1 TDR-005](#tdr-005) · [限制 TDR-006](#tdr-006) · [唯一性 TDR-007](#tdr-007) · [低阶 TDR-008](#tdr-008) · [首项 TDR-009](#tdr-009) |
| 定理 3.1 需要什么补充条件 | [闭区间 HOBF-009](#hobf-009) · [沿解充分条件 HOBF-010](#hobf-010) · [等价式 HOBF-011](#hobf-011) · [原书条件反例](Assumptions.md#hobf-exit) |
| 最后一层接触边界后如何判断 | [时间闭性 HOBF-012](#hobf-012) · [切触判据 HOBF-013](#hobf-013) · [严格条件 HOBF-014](#hobf-014) · [邻域条件 HOBF-015](#hobf-015) |
| 给定初值如何逐层选增益 | [前缀 HOBF-016](#hobf-016) · [零层 HOBF-017](#hobf-017) · [障碍 HOBF-018](#hobf-018) · [阈值 HOBF-019](#hobf-019) · [K 类 HOBF-020](#hobf-020) · [构造 HOBF-021](#hobf-021) |
| 各层初值严格正时能保证什么 | [包含 HOBF-022](#hobf-022) · [解段 HOBF-023](#hobf-023) · [指定斜率 HOBF-024](#hobf-024) · [下界存在 HOBF-025](#hobf-025) · [严格交集 HOBF-026](#hobf-026) |
| 定义 3.2 如何展开 | [零阶 HOBF-003](#hobf-003) · [递推 HOBF-004](#hobf-004) · [交集 HOBF-005](#hobf-005) · [原始约束 HOBF-006](#hobf-006) · [增益零点 HOBF-007](#hobf-007) · [沿解导数 HOBF-008](#hobf-008) |
| 没有控制输入的标量递推如何保号 | [扩展 K 类 FND-012](#fnd-012) · [标量比较 FND-013](#fnd-013) · [负值段 HOBF-001](#hobf-001) · [整段递推 HOBF-002](#hobf-002) |
| 时变集合如何组合及向右延续 | [固定集合 INV-018](#inv-018) · [二元交 INV-019](#inv-019) · [任意交 INV-020](#inv-020) · [闭集延续 INV-021](#inv-021) · [局部判据 INV-022](#inv-022) |
| 时变输出和状态输出如何沿解求导 | [全导数分解 DYN-005](#dyn-005) · [时变输出 DYN-006](#dyn-006) · [闭环状态输出 DYN-007](#dyn-007) |
| 定义 3.1 的输入项何时首次出现 | [零阶 RD-001](#rd-001) · [递推 RD-002](#rd-002) · [输入依赖 RD-003](#rd-003) · [一阶判据 RD-004](#rd-004) · [首次非零 RD-006](#rd-006) |
| 换一个区域，相对阶是否改变 | [限制 RD-005](#rd-005) · [相交区域 RD-007](#rd-007) · [唯一性 RD-008](#rd-008) |
| 如何得到输出沿解的高阶导数 | [低阶漂移项 RD-009](#rd-009) · [末个漂移项 RD-010](#rd-010) · [低阶导数 RD-011](#rd-011) · [第 $m$ 阶导数 RD-012](#rd-012) |
| 上确界或下确界达标，何时能选出实际输入 | [紧集取最大值 CBF-011](#cbf-011) · [紧集取最小值 CLF-005](#clf-005) · [紧盒可行性 QP-008](#qp-008) |
| 初值不安全时，违反量和距离会趋零吗 | [指数界 CBF-007](#cbf-007) · [违反量趋零 CBF-008](#cbf-008) · [误差界 CBF-009](#cbf-009) · [紧集条件 CBF-010](#cbf-010) |
| 定理 2.1，闭环是否保持安全 | [状态反馈 CBF-001](#cbf-001) · [时间输入 CBF-002](#cbf-002) · [只检查零水平集 CBF-003](#cbf-003) |
| 已有安全性，如何证明式 (2.11) 的状态约束 | [安全集包含于状态域 INV-017](#inv-017) · [同一闭环的交集 INV-002](#inv-002) · [反例](Assumptions.md#state-domain) |
| 如何验证边界条件 | [上升方向 CBF-004](#cbf-004) · [K 类零点 CBF-005](#cbf-005) · [一般向量场 INV-004](#inv-004) |
| 如何从安全性反推起点的导数符号 | [单条解 INV-011](#inv-011) · [闭区间 INV-012](#inv-012) · [半轴 INV-013](#inv-013) |
| 式 (2.6) 在什么条件下双向成立 | [任意时刻的充分性 INV-014](#inv-014) · [时变场 INV-015](#inv-015) · [自治场 INV-016](#inv-016) |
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
| 松弛比较和极限需要哪些基础引理 | [闭区间 FND-006](#fnd-006) · [趋零 FND-007](#fnd-007) · [最终有界 FND-008](#fnd-008) · [上极限 FND-009](#fnd-009) · [跟踪 FND-010](#fnd-010) |
| 沿解如何估计带松弛的 CLF | [硬约束 RCLF-001](#rclf-001) · [链式法则 RCLF-002](#rclf-002) · [函数值 RCLF-003](#rclf-003) · [零松弛 RCLF-004](#rclf-004) · [趋零 RCLF-005](#rclf-005) |
| 非零常目标的跟踪界 | [区间误差 RCLF-006](#rclf-006) · [指数界 RCLF-007](#rclf-007) · [最终有界 RCLF-008](#rclf-008) · [上极限 RCLF-009](#rclf-009) · [渐近跟踪 RCLF-010](#rclf-010) |
| 式 (2.20) 的二次型有哪些性质 | [非负性 OCP-010](#ocp-010) · [统一二次界 OCP-011](#ocp-011) |
| 如何从式 (2.21) 获得反馈安全性 | [最优到可行 FB-001](#fb-001) · [不变性 FB-002](#fb-002) · [沿解 FB-003](#fb-003) · [交集 FB-004](#fb-004) |
| 如何同时证明安全与跟踪 | [有限时域 OCP-012](#ocp-012) · [全局解 FB-005](#fb-005) · [误差上极限 FB-006](#fb-006) · [渐近收敛 FB-007](#fb-007) |
| 如何把安全证明推广到任意起点 | [标量引理 FND-011](#fnd-011) · [区间 CBF-006](#cbf-006) · [起点零 INV-005](#inv-005) · [单点 INV-006](#inv-006) |
| 如何处理区间、延拓与半轴 | [限制 INV-007](#inv-007) · [相邻区间 INV-008](#inv-008) · [半轴 INV-009](#inv-009) · [延拓 INV-010](#inv-010) |
| 采样时刻是否覆盖时间域 | [正周期 SD-001](#sd-001) · [索引 SD-002](#sd-002) · [活动段 SD-003](#sd-003) · [覆盖 SD-004](#sd-004) · [充要条件 SD-005](#sd-005) |
| 零阶保持如何施加 | [段内 SD-006](#sd-006) · [更新点 SD-007](#sd-007) · [反馈 SD-008](#sd-008) · [保持方程 SD-018](#sd-018) |
| 在有限段上如何拼接 | [覆盖 SD-009](#sd-009) · [安全 SD-010](#sd-010) · [端点 SD-011](#sd-011) · [分段解 SD-012](#sd-012) |
| 如何从分段解证明连续性与全程安全 | [有限段连续 SD-013](#sd-013) · [半轴连续 SD-014](#sd-014) · [逐段传递 SD-015](#sd-015) · [区间不变性 SD-016](#sd-016) · [安全等价 SD-017](#sd-017) |
| 有限段能否保证从初值到终点安全 | [活动段 SD-021](#sd-021) · [末段 SD-022](#sd-022) · [分段方程 OCP-014](#ocp-014) · [分段安全 OCP-015](#ocp-015) |
| 拼接轨迹何时能作为经典解 | [连续性 OCP-017](#ocp-017) · [速度匹配 OCP-018](#ocp-018) · [原问题 OCP-019](#ocp-019) · [带松弛 OCP-021](#ocp-021) |
| 如何分段计算两种有限时域代价 | [可积性 SD-023](#sd-023) · [加和 SD-024](#sd-024) · [原问题 OCP-023](#ocp-023) · [带松弛 OCP-025](#ocp-025) |
| 怎样保证两次更新之间安全 | [整段 CBF 行 SD-019](#sd-019) · [采样裕度 SD-020](#sd-020) · [单积分器示例 `safe_period_iff`](../Examples/SampledIntegrator.lean#L180) · [调用及适用范围](LibraryUsage.md#sampled-integrator) · [反例](Assumptions.md#sampled) |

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
| 适用限制 | 仅在一条轨迹仍安全时检查输入不够，见[反例一](Assumptions.md#case-1)。要保证每个安全初值都有解，还须验证前向完备性，见 [INV-001](#inv-001)。 |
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

## 障碍违反量与安全集距离

<a id="cbf-007"></a>

### CBF-007 · 障碍违反量的指数上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential upper bound on barrier violation |
| 来源 | [原书第 2 章](Assumptions.md#violation)，印刷第 10 页，PDF 第 27 页，式 (2.9)–(2.10) 与 [FND-003](#fnd-003) |
| 数学假设 | 给定 $x$ 和 $b$，在 $[a,\infty)$ 上 $b\circ x$ 有域内导数 $d(s)$，满足 $d(s)+c\,b(x(s))\ge0$，且 $a\le t$。 |
| 数学结论 | 令 $D_b(z)=\max(0,-b(z))$，则 $D_b(x(t))\le e^{-c(t-a)}D_b(x(a))$。 |
| Lean 声明 | [`SafeAutonomyCBF.barrierViolation_le_exp`](../ILeanSafeAutonomyCBF/CBF/Violation.lean#L30) |
| 适用限制 | 可从不安全初值出发。$c$ 为任意实数，衰减需 $c>0$。无需对正部求导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-008"></a>

### CBF-008 · 正衰减率下的障碍违反量趋零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vanishing barrier violation for a positive rate |
| 来源 | [原书第 2 章](Assumptions.md#violation)，印刷第 10 页，PDF 第 27 页，式 (2.9)–(2.10) 与 [CBF-007](#cbf-007) |
| 数学假设 | 在整个 $[a,\infty)$ 上，$b\circ x$ 有域内导数 $d(s)$ 且 $d(s)+c\,b(x(s))\ge0$，其中 $c>0$。 |
| 数学结论 | 当 $t\to\infty$ 时，$D_b(x(t))=\max(0,-b(x(t)))\to0$。 |
| Lean 声明 | [`SafeAutonomyCBF.tendsto_barrierViolation`](../ILeanSafeAutonomyCBF/CBF/Violation.lean#L42) |
| 适用限制 | 需要沿给定轨迹验证，含仍在安全集外的时刻。单独使用不保证距离趋零，见[反例二十六](Assumptions.md#violation-far)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-009"></a>

### CBF-009 · 由误差界推出安全集距离趋零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convergence in distance via an error bound |
| 来源 | [原书第 2 章](Assumptions.md#violation)，印刷第 10 页，PDF 第 27 页，式 (2.10) 后关于集合吸引的讨论，项目补充比较条件 |
| 数学假设 | 在伪度量空间中，$D_b(x(t))\to0$。$\omega$ 在 $0$ 连续且 $\omega(0)=0$。对所有充分大的 $t$，$d(x(t),C)\le\omega(D_b(x(t)))$，其中 $C=\{b\ge0\}$。 |
| 数学结论 | 到安全集的距离 $\operatorname{infDist}(x(t),C)$ 趋零。 |
| Lean 声明 | [`SafeAutonomyCBF.tendsto_infDist_of_errorBound`](../ILeanSafeAutonomyCBF/CBF/Violation.lean#L59) |
| 适用限制 | 采用 Mathlib 的实值距离，空集时该量恒为零。解释为集合吸引时须另证 $C$ 非空。不推出有限时间进入，见[反例二十七](Assumptions.md#asymptotic-entry)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-010"></a>

### CBF-010 · 紧集上的违反量趋零与集合吸引

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attraction from vanishing violation on a compact tail |
| 来源 | [原书第 2 章](Assumptions.md#violation)，印刷第 10 页，PDF 第 27 页，式 (2.10) 后关于集合吸引的讨论，项目补充紧性条件 |
| 数学假设 | 在伪度量空间中，$D_b(x(t))\to0$。存在紧集 $K$，使所有充分大的 $t$ 都有 $x(t)\in K$，且 $b$ 在 $K$ 上连续。 |
| 数学结论 | 令 $C=\{b\ge0\}$，则 $K\cap C\ne\varnothing$ 且 $\operatorname{infDist}(x(t),C)\to0$。 |
| Lean 声明 | [`SafeAutonomyCBF.tendsto_infDist_of_compact`](../ILeanSafeAutonomyCBF/CBF/Violation.lean#L71) |
| 适用限制 | 无须给定误差界。紧集内存在安全点不代表轨迹会到达该点，也不提供收敛速率，见[紧集调用](../Tests/Counterexamples/AsymptoticEntry.lean#L56)。 |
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
| 适用限制 | 须使用同一个 $c_3$。仅有下确界条件不够，见[反例二](Assumptions.md#case-2)。估计针对已有解。 |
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
| 适用限制 | 这是函数值估计。允许正残差的松弛条件通常不足，见[反例四](Assumptions.md#case-4)。 |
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

## 紧输入集上的极值与实际输入

<a id="cbf-011"></a>

### CBF-011 · 紧输入集上的 CBF 最大值与安全输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment of the CBF maximum on a compact input set |
| 来源 | [极值与实际输入](Assumptions.md#attainment)，原书定义 2.3、式 (2.13)，印刷第 11 页，PDF 第 28 页，项目补充紧性条件 |
| 数学假设 | $S$ 满足 `IsCBFWith b α`，允许输入集 $U$ 紧，$x\in C=\{b\ge0\}$。 |
| 数学结论 | 存在 $u\in U$ 使 $B_x(u)\ge0$ 且对每个 $v\in U$ 都有 $B_x(v)\le B_x(u)$，其中 $B_x$ 是式 (2.13) 的左端行值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCBFWith.exists_isMaxOn`](../ILeanSafeAutonomyCBF/Constraints/Attainment.lean#L26) |
| 适用限制 | 给定安全点时，证书排除空输入集。仅有闭性不足，见[反例二十八](Assumptions.md#unattained-cbf)。[QP-008](#qp-008) 将结果用于紧输入盒。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="clf-005"></a>

### CLF-005 · 紧输入集上的 CLF 最小值与下降输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment of the CLF minimum on a compact input set |
| 来源 | [极值与实际输入](Assumptions.md#attainment)，原书定义 2.4、式 (2.16)，印刷第 13 页，PDF 第 30 页，项目补充紧性条件 |
| 数学假设 | $S$ 满足 `IsCLFWith V c₁ c₂ c₃`，允许输入集 $U$ 紧，$x$ 为任意状态。 |
| 数学结论 | 存在 $u\in U$ 使 $D_x(u)\le0$ 且对每个 $v\in U$ 都有 $D_x(u)\le D_x(v)$，其中 $D_x$ 是式 (2.16) 使用同一 $c_3$ 的行值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCLFWith.exists_isMinOn`](../ILeanSafeAutonomyCBF/Constraints/Attainment.lean#L40) |
| 适用限制 | 只保证该状态的硬 CLF 输入存在。与 CBF 行的联合可行性及反馈正则性须另证。一般闭集见[反例二十九](Assumptions.md#unattained-clf)。 |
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
| 适用限制 | 仅在交集上检查两条 CBF 不等式不够，见[反例三](Assumptions.md#case-3)。 |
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

<a id="inv-011"></a>

### INV-011 · 单条安全解在起点的边界必要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Boundary necessity along a single solution |
| 来源 | [式 (2.6)](Assumptions.md#nagumo) 的沿解必要性 |
| 数学假设 | $x$ 是时间域 $I$ 上的解，$I$ 包含 $a$ 的右邻域及 $a$。$b$ 在 $x(a)$ 可微，$b(x(a))=0$，且解在 $a$ 右侧充分近处安全。 |
| 数学结论 | $Db(x(a))F(a,x(a))\ge 0$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsSolutionOn.boundary_nonneg`](../ILeanSafeAutonomyCBF/Invariance/Nagumo.lean#L30) |
| 适用限制 | 只检验该解的起点，无需正则零水平集或解的唯一性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-012"></a>

### INV-012 · 非退化闭区间左端的边界必要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Boundary necessity at the start of a nontrivial interval |
| 来源 | [式 (2.6)](Assumptions.md#nagumo) 的区间推论 |
| 数学假设 | $a<d$，安全集在 $[a,d]$ 上不变，$b$ 在零水平点 $z$ 可微，且存在从 $(a,z)$ 出发、定义在该闭区间的解。 |
| 数学结论 | $Db(z)F(a,z)\ge 0$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsForwardInvariantOn.boundary_nonneg`](../ILeanSafeAutonomyCBF/Invariance/Nagumo.lean#L43) |
| 适用限制 | 区间退化为单点时无法由不变性确定速度方向。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-013"></a>

### INV-013 · 给定起始时刻的半轴边界必要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Boundary necessity for a given starting time |
| 来源 | [式 (2.6)](Assumptions.md#nagumo) 的半轴必要性 |
| 数学假设 | 安全集从 $a$ 起在半轴上不变，$b$ 在零水平点 $z$ 可微，且存在从 $(a,z)$ 出发的半轴解。 |
| 数学结论 | $Db(z)F(a,z)\ge 0$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsForwardInvariantFrom.boundary_nonneg`](../ILeanSafeAutonomyCBF/Invariance/Nagumo.lean#L54) |
| 适用限制 | 只约束时刻 $a$。其他初值有解不能代替该点有解，见[反例十六](Assumptions.md#case-16)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-014"></a>

### INV-014 · 任意起始时刻的正则边界充分性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Regular boundary sufficiency from any starting time |
| 来源 | [式 (2.6)](Assumptions.md#nagumo) 的时间平移推广 |
| 数学假设 | $F$ 联合局部 Lipschitz，$b\in C^1$。每个零水平点 $z$ 都存在 $v$ 使 $Db(z)v>0$，且对所有 $t\ge a$ 有 $Db(z)F(t,z)\ge0$。 |
| 数学结论 | 安全集从 $a$ 起在半轴上前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.forwardInvariantFrom_of_boundary`](../ILeanSafeAutonomyCBF/Invariance/Nagumo.lean#L64) |
| 适用限制 | 平移时间后使用 [INV-004](#inv-004)，只约束已有半轴解，不保证解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-015"></a>

### INV-015 · 时变场的全起始时刻边界充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Time-dependent boundary criterion at all starting times |
| 来源 | [式 (2.6)](Assumptions.md#nagumo) 的时变推广 |
| 数学假设 | $F$ 联合局部 Lipschitz，$b\in C^1$，每个零水平点有严格上升方向。对每个 $t\ge a$ 及每个零水平点 $z$，存在从 $(t,z)$ 出发的半轴解。 |
| 数学结论 | 安全集从每个 $t\ge a$ 起都前向不变，当且仅当对每个这样的 $t$ 及零水平点 $z$ 都有 $Db(z)F(t,z)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.forall_forwardInvariantFrom_iff_boundary`](../ILeanSafeAutonomyCBF/Invariance/Nagumo.lean#L87) |
| 适用限制 | 仅固定一个初始时刻不够，见[反例二十一](Assumptions.md#case-21)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-016"></a>

### INV-016 · 自治场的正则边界充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Autonomous regular boundary criterion |
| 来源 | [式 (2.6)](Assumptions.md#nagumo) 的自治正则版本 |
| 数学假设 | $f$ 局部 Lipschitz，$b\in C^1$，每个零水平点 $z$ 有严格上升方向，且存在从 $(0,z)$ 出发的半轴解。 |
| 数学结论 | 安全集对 $\dot x=f(x)$ 前向不变，当且仅当每个零水平点 $z$ 都满足 $Db(z)f(z)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.forwardInvariant_iff_boundary_autonomous`](../ILeanSafeAutonomyCBF/Invariance/Nagumo.lean#L101) |
| 适用限制 | 充分性需要此处的正则表示，见[反例二十](Assumptions.md#case-20)。适用于单个光滑不等式。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-017"></a>

### INV-017 · 从不变安全集到沿解的状态约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State constraint along solutions starting in an invariant subset |
| 来源 | [式 (2.11) 和定义 2.2](Assumptions.md#state-domain) 的项目推论 |
| 数学假设 | $C$ 对给定向量场 $F$ 前向不变，$C\subseteq X$。$x$ 为 $F$ 在 $[0,\infty)$ 上的解，且 $x(0)\in C$。 |
| 数学结论 | 对每个 $t\ge0$，有 $x(t)\in X$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsForwardInvariant.mem_of_subset`](../ILeanSafeAutonomyCBF/Invariance/Basic.lean#L32) |
| 适用限制 | 不要求 $X$ 闭，不给出从 $X\setminus C$ 出发的保证。若 $C$ 与 $X$ 分别对同一闭环不变，可用 [INV-002](#inv-002) 处理交集初值。 |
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
| 适用限制 | 只断言给定的零初值解保持为零。[单积分器测试](../Tests/Chapter2.lean#L102)另用前向完备性提供解。 |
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
| 适用限制 | 起点只需右导数。$c$ 可为任意实数，只有 $c>0$ 时指数因子才衰减。式 (2.10) 的正部估计见 [CBF-007](#cbf-007)，距离比较另见 [CBF-009](#cbf-009) 和 [CBF-010](#cbf-010)。 |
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
| Lean 声明 | [`SafeAutonomyCBF.nonneg_of_deriv_nonneg_of_neg`](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean#L46) |
| 适用限制 | 须在负值处控制导数。只在零点控制导数无法照此推导。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 约束与点态联合可行性

本组条目自 [`v0.2.0`](https://github.com/luigi1gpt/iLean_safeAutonomyCBF/releases/tag/v0.2.0) 起提供。定义见[仿射约束](../ILeanSafeAutonomyCBF/Constraints/Affine.lean)和[联合可行性](../ILeanSafeAutonomyCBF/Constraints/JointFeasibility.lean)。[两条约束的冲突反例](../Tests/Counterexamples/JointFeasibility.lean)在回归测试中验证。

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
| 适用限制 | 逆命题一般不成立。即使只有两条一维仿射约束且允许集为闭区间，仍可能冲突，见[反例五](Assumptions.md#case-5)。 |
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
| 适用限制 | 任意线性坐标可能忽略某些方向，不能对一般 `InputBox` 直接使用。见[二维退化盒测试](../Tests/Pointwise.lean#L169)。 |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.Feasible.toOCP`](../ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean#L27) |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.IsFeasible.toOCP`](../ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean#L33) |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.isFeasible_iff_exists_safe_path`](../ILeanSafeAutonomyCBF/OptimalControl/Feasibility.lean#L40) |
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
| 适用限制 | 没有要求 $p$ 非负，也未推出凸性。[负权测试](../Tests/Pointwise.lean#L174)只检验连续性。 |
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

<a id="opt-014"></a>

### OPT-014 · 标量区间投影给出零松弛最优解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | An optimal zero-slack pair by projection onto a scalar interval |
| 来源 | 第 3.5 节的项目补充，提炼自[反例 54 的逐点优化](Chapter3Coverage.md#held-comparison-54) |
| 数学假设 | `PointProblem ℝ` 的硬输入集为 $[l,h]$，$l\le h$，硬可行输入上的代价为 $(u-r)^2$，结构已要求松弛罚权非负。令 $p=\max(l,\min(h,r))$，软行残差在 $p$ 处非正。 |
| 数学结论 | 完整决策 $(p,0)$ 是全局最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.isOptimal_project_Icc`](../ILeanSafeAutonomyCBF/Optimization/ScalarInterval.lean#L40) |
| 适用限制 | 只需检查投影点的残差。零罚权时最优松弛量可能不唯一，见[测试](../Tests/ScalarInterval.lean#L40)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-015"></a>

### OPT-015 · 正罚权下标量区间最优决策的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact scalar interval optimizer with a positive slack penalty |
| 来源 | 第 3.5 节的项目补充，提炼自[反例 54 的逐点优化](Chapter3Coverage.md#held-comparison-54) |
| 数学假设 | 硬输入集为 $[l,h]$，硬可行输入上的代价为 $(u-r)^2$，松弛罚权严格为正，$p=\max(l,\min(h,r))$ 处的软行残差非正。无需预设 $l\le h$。 |
| 数学结论 | 决策 $z$ 最优当且仅当 $l\le h$ 且 $z=(p,0)$。非空区间的最优决策唯一。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.isOptimal_iff_project_Icc`](../ILeanSafeAutonomyCBF/Optimization/ScalarInterval.lean#L59) |
| 适用限制 | 这是单个时刻的最优性判据。对照[反例 54](Assumptions.md#held-comparison-54)，采样后沿整段是否满足约束须另证。 |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L35) |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_isFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L43) |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.Feasible.pointwise_feasible`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L49) |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_mem_iff`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L55) |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_feasibleSet_eq`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L75) |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_convex`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L100) |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_isQP`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L105) |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_isFeasible_of_cbf`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L113) |
| 适用限制 | 由 [CBF-011](#cbf-011) 取得安全输入，再由 [QP-002](#qp-002) 选取松弛量。只提供逐点存在性，不保证零松弛、正则反馈或全程解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="qp-009"></a>

### QP-009 · 式 (2.21) 的最优解存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a pointwise CBF optimizer |
| 来源 | [原书式 (2.21)](BookMap.md#step-7) 的项目推论，印刷第 16 页 |
| 数学假设 | 输入盒紧，当前状态问题可行，$u\mapsto\mathcal C(\lVert u\rVert)$ 连续。 |
| 数学结论 | 存在使式 (2.21) 的代价最小的决策对。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_hasOptimum`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L121) |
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
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwise_hasUniqueOptimum`](../ILeanSafeAutonomyCBF/Synthesis/CBFQP.lean#L135) |
| 适用限制 | 只对固定状态作结论。[反例十五](Assumptions.md#case-15)表明逐点唯一最优反馈在式 (2.17) 和 (2.20) 下均可能非全程最优。[反例三十](Assumptions.md#case-30)表明最优反馈仍可在安全集内部跳变。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 松弛下降与常目标跟踪

记 $v(t)=V(x(t))$，$c>0$ 为下降速率，$M$ 为实际松弛量的上界，$K$ 为常目标。`RelaxedAlong` 将解、允许输入和松弛 CLF 不等式放在同一时间域上。见[证明与适用边界](Assumptions.md#feedback)。

<a id="fnd-006"></a>

### FND-006 · 闭区间上带常数余项的指数估计

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential comparison with a constant forcing term |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目引理，印刷第 15–16 页 |
| 数学假设 | $a\le t$，$c>0$，$v$ 在 $[a,t]$ 上有区间内导数，$v'+cv\le M$。 |
| 数学结论 | $v(t)\le e^{-c(t-a)}v(a)+(M/c)(1-e^{-c(t-a)})$。 |
| Lean 声明 | [`SafeAutonomyCBF.relaxed_bound_of_deriv`](../ILeanSafeAutonomyCBF/Foundations/RelaxedBound.lean#L24) |
| 适用限制 | $M$ 可为任意实数。没有假定区间外存在解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-007"></a>

### FND-007 · 扰动趋零时标量函数趋零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vanishing forcing and scalar decay |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目引理，印刷第 15–16 页 |
| 数学假设 | 半轴上 $v\ge0$ 且有区间内导数，$v'+cv\le\delta$，$c>0$ 且 $\delta(t)\to0$。 |
| 数学结论 | $v(t)\to0$。 |
| Lean 声明 | [`SafeAutonomyCBF.tendsto_zero_of_relaxed_deriv`](../ILeanSafeAutonomyCBF/Foundations/RelaxedBound.lean#L50) |
| 适用限制 | 无需松弛连续、非负或在整个半轴上一致有界。未给出指数速率。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-008"></a>

### FND-008 · 跟踪误差最终进入较大的球

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Eventual tracking in enlarged balls |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目引理，印刷第 15–16 页 |
| 数学假设 | $c,c_1>0$，$M\ge0$，半轴上有 $c_1\lVert x-K\rVert^2\le v$ 和 FND-006 的估计。 |
| 数学结论 | 每个 $R>\sqrt{M/(cc_1)}$ 都满足充分晚时 $\lVert x(t)-K\rVert\le R$。 |
| Lean 声明 | [`SafeAutonomyCBF.tracking_eventually_le`](../ILeanSafeAutonomyCBF/Foundations/TrackingBound.lean#L27) |
| 适用限制 | 一般不能将 $R$ 直接取作临界半径。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-009"></a>

### FND-009 · 从标量上界得到误差上极限

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Tracking limsup from a scalar bound |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目引理，印刷第 15–16 页 |
| 数学假设 | $c,c_1>0$，$M\ge0$，半轴上有跟踪误差二次下界和 FND-006 的估计。 |
| 数学结论 | $\limsup_{t\to\infty}\lVert x(t)-K\rVert\le\sqrt{M/(cc_1)}$。 |
| Lean 声明 | [`SafeAutonomyCBF.tracking_limsup_le`](../ILeanSafeAutonomyCBF/Foundations/TrackingBound.lean#L49) |
| 适用限制 | 实际最终有界性另见 FND-008。正半径允许误差不趋零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-010"></a>

### FND-010 · 从非负值函数趋零得到状态跟踪

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Tracking from a vanishing value function |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目引理，印刷第 15–16 页 |
| 数学假设 | 半轴上 $c_1\lVert x(t)-K\rVert^2\le v(t)$，$c_1>0$，$v(t)\to0$。 |
| 数学结论 | $x(t)\to K$。 |
| Lean 声明 | [`SafeAutonomyCBF.tracking_tendsto_of_value`](../ILeanSafeAutonomyCBF/Foundations/TrackingBound.lean#L60) |
| 适用限制 | 只要求沿轨迹的二次下界，目标为常量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rclf-001"></a>

### RCLF-001 · 从硬下降约束构造零松弛轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero-slack trajectory from hard CLF selection |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 给定定义 2.4 的证书、时间集上的解，实际控制逐时属于相应 `clfInputs`。 |
| 数学结论 | 得到同一解上松弛恒零的 `RelaxedAlong`。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCLFWith.relaxedAlong_zero`](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean#L38) |
| 适用限制 | 只验证定义中的下确界不足以提供实际控制条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rclf-002"></a>

### RCLF-002 · 沿松弛轨迹计算导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Chain rule along a relaxed trajectory |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 给定 `RelaxedAlong` 和时间域中的时刻。 |
| 数学结论 | $V\circ x$ 在时间域内的导数由 $L_fV+L_gV\,k$ 给出。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong.hasDerivWithinAt`](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean#L47) |
| 适用限制 | 端点只断言相对时间域的导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rclf-003"></a>

### RCLF-003 · 有界松弛下的函数值估计

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Value estimate under bounded slack |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 给定时间域 $I$ 上的 `RelaxedAlong`，$a\le t$，$[a,t]\subseteq I$，并且对每个 $s\in[a,t]$ 都有 $\delta(s)\le M$。 |
| 数学结论 | $V(x(t))\le e^{-c(t-a)}V(x(a))+(M/c)(1-e^{-c(t-a)})$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong.value_le`](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean#L55) |
| 适用限制 | 允许 $a=t$。若 $a>t$，`Icc a t` 为空，见[反例二十五](Assumptions.md#case-25)。只需沿解的松弛上界，无须全局硬 CLF 证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rclf-004"></a>

### RCLF-004 · 零松弛时的函数值指数界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential decay at zero slack |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 给定零松弛的 `RelaxedAlong`，$a\le t$ 且 $[a,t]$ 在时间域内。 |
| 数学结论 | $V(x(t))\le e^{-c(t-a)}V(x(a))$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong.value_le_exp`](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean#L64) |
| 适用限制 | 仅沿给定解。要得到状态范数界还要用二次比较。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rclf-005"></a>

### RCLF-005 · 松弛趋零时的函数值收敛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Value convergence with vanishing slack |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | `RelaxedAlong` 在整个半轴成立，沿解 $V\ge0$ 且实际松弛趋零。 |
| 数学结论 | $V(x(t))\to0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong.tendsto_value_zero`](../ILeanSafeAutonomyCBF/CLF/Relaxed.lean#L69) |
| 适用限制 | 未假设松弛按指数衰减，未推出统一衰减率。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rclf-006"></a>

### RCLF-006 · 任意闭区间上的跟踪误差估计

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-interval tracking error bound |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 给定时间域 $I$ 上的 `RelaxedAlong`，$a\le t$，$[a,t]\subseteq I$，对每个 $s\in[a,t]$ 都有 $\delta(s)\le M$。另有 $c_1>0$ 且终点 $c_1\lVert x(t)-K\rVert^2\le V(x(t))$。 |
| 数学结论 | $\lVert x(t)-K\rVert\le\sqrt{(e^{-c(t-a)}V(x(a))+(M/c)(1-e^{-c(t-a)}))/c_1}$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong.error_le`](../ILeanSafeAutonomyCBF/CLF/Tracking.lean#L27) |
| 适用限制 | 只涉及这段已有解，不保证解能继续延拓。允许 $a=t$，不可反向使用，见[反例二十五](Assumptions.md#case-25)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rclf-007"></a>

### RCLF-007 · 零松弛的跟踪误差指数界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential tracking with zero slack |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | RCLF-004 的假设，初始和终止时刻分别有系数 $c_2,c_1>0$ 的误差二次上、下界。 |
| 数学结论 | $\lVert x(t)-K\rVert\le\sqrt{c_2/c_1}e^{-c(t-a)/2}\lVert x(a)-K\rVert$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong.error_le_exp`](../ILeanSafeAutonomyCBF/CLF/Tracking.lean#L34) |
| 适用限制 | $K=0$ 时恢复定理 2.2 的单解估计。全局稳定仍须量化相应解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rclf-008"></a>

### RCLF-008 · 有界松弛下的最终有界性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ultimate boundedness with relaxed CLF descent |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 半轴上的 `RelaxedAlong`，沿解有系数 $c_1>0$ 的误差二次下界，$\delta\le M$，$M\ge0$。 |
| 数学结论 | 误差最终不超过任意给定的 $R>\sqrt{M/(cc_1)}$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong.eventually_error_le`](../ILeanSafeAutonomyCBF/CLF/Tracking.lean#L42) |
| 适用限制 | 进入时间可以依赖所选解和半径。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rclf-009"></a>

### RCLF-009 · 有界松弛下的跟踪误差上极限

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ultimate tracking radius with bounded slack |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 半轴上的 `RelaxedAlong`，沿解有系数 $c_1>0$ 的误差二次下界，$\delta\le M$，$M\ge0$。 |
| 数学结论 | $\limsup_{t\to\infty}\lVert x(t)-K\rVert\le\sqrt{M/(cc_1)}$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong.limsup_error_le`](../ILeanSafeAutonomyCBF/CLF/Tracking.lean#L50) |
| 适用限制 | 未断言误差有极限或最终落入半径恰为该数值的球。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rclf-010"></a>

### RCLF-010 · 松弛趋零时跟踪常目标

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Tracking a fixed target under vanishing slack |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 半轴上的 `RelaxedAlong`，沿解有系数 $c_1>0$ 的误差二次下界且 $\delta(t)\to0$。 |
| 数学结论 | $x(t)\to K$，允许 $K\ne0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RelaxedAlong.tendsto_target`](../ILeanSafeAutonomyCBF/CLF/Tracking.lean#L58) |
| 适用限制 | 没有给出收敛速度。时变参考还需计算参考变化。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 从可行反馈到安全与收敛

以下结果使用式 (2.20) 的目标二次型及式 (2.21) 的决策对。`FeasibleFeedback` 要求所选决策在整个安全集上可行。使用[调用示例](LibraryUsage.md#feedback)核对哪些条件必须沿实际解验证。

<a id="ocp-010"></a>

### OCP-010 · 目标二次型非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegativity of the target quadratic |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 式 (2.20) 的 `CBFData`，连续双线性型对非零误差正定。 |
| 数学结论 | 每个 $z$ 都有 $V(z)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.V_nonneg`](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticBounds.lean#L24) |
| 适用限制 | 适用于一般实赋范空间，单凭正定性未给出统一下界。见[非零目标测试](../Tests/OptimalControl.lean#L109)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-011"></a>

### OCP-011 · 有限维正定二次型的统一双侧界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform quadratic bounds in finite dimensions |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | `CBFData` 的状态空间为有限维实赋范空间。 |
| 数学结论 | 存在 $c_1,c_2>0$，所有 $z$ 满足 $c_1\lVert z-K\rVert^2\le V(z)\le c_2\lVert z-K\rVert^2$。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.exists_quadratic_bounds`](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticBounds.lean#L31) |
| 适用限制 | 含零维情形。存在性证明没有计算数值常数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fb-001"></a>

### FB-001 · 最优反馈推出可行反馈

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of an optimal selector |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 每个非负时刻、每个安全状态上都选择式 (2.21) 的最优决策。 |
| 数学结论 | 同一对控制与松弛函数构成 `FeasibleFeedback`。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.OptimalFeedback.feasible`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackSafety.lean#L35) |
| 适用限制 | 只传递可行性。连续性和局部 Lipschitz 性不能由最优性推出，见[反例三十](Assumptions.md#case-30)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fb-002"></a>

### FB-002 · 可行反馈保持安全集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance under a feasible feedback |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 在全安全集上选择可行决策，同一系统和增益满足定义 2.3，实际控制函数 $k$ 联合局部 Lipschitz。 |
| 数学结论 | 闭环保持 $b\ge0$ 的安全集。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.FeasibleFeedback.forwardInvariant`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackSafety.lean#L39) |
| 适用限制 | 复用定理 2.1，仅对已有全局解。无需松弛量局部 Lipschitz。[反例三十](Assumptions.md#case-30)说明 QP-010 和 FB-001 不能替代控制律的正则性假设。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fb-003"></a>

### FB-003 · 从安全集上的反馈到沿解可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasible decisions along safe-start solutions |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | FB-002 的假设，给定全局解与安全初值。 |
| 数学结论 | 每个 $t\ge0$ 时实际决策在 $x(t)$ 处可行。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.FeasibleFeedback.along`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackSafety.lean#L45) |
| 适用限制 | 仅在初始时刻求解一次不能提供这些条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fb-004"></a>

### FB-004 · 同一可行反馈保持安全集族的交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Intersection safety with one feasible feedback |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 同一系统与控制律，对每个安全集分别满足 FB-002 的假设，允许不同松弛。 |
| 数学结论 | 所有安全集的交集前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.forwardInvariant_iInter_of_feasibleFeedback`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackSafety.lean#L54) |
| 适用限制 | 只在交集内验证共同反馈不够，见反例三。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-012"></a>

### OCP-012 · 从有限时域问题提取松弛下降条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Relaxed descent from a finite-horizon path |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | 式 (2.20) 有一组可行的状态、控制与松弛轨迹。 |
| 数学结论 | 在 $[0,T]$ 上得到相同轨迹的 `RelaxedAlong`。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.Feasible.relaxedAlong`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackTracking.lean#L27) |
| 适用限制 | 不能从有限时域条件推出渐近结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fb-005"></a>

### FB-005 · 从可行反馈提取松弛下降条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Relaxed descent from feasible feedback |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | FB-002 的假设以及安全初值出发的已有全局解。 |
| 数学结论 | 得到 $[0,\infty)$ 上的 `RelaxedAlong`，松弛函数为 $t\mapsto\delta(t,x(t))$。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.FeasibleFeedback.relaxedAlong`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackTracking.lean#L34) |
| 适用限制 | 由安全性确保在每个时刻都能使用反馈的可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fb-006"></a>

### FB-006 · 同一解上的安全性与误差上极限

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint safety and tracking radius |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | FB-005 的假设，安全集上有系数 $c_1>0$ 的误差二次下界，沿解 $\delta\le M$、$M\ge0$。 |
| 数学结论 | 安全性与 $\limsup_{t\to\infty}\lVert x(t)-K\rVert\le\sqrt{M/(\epsilon c_1)}$ 同时成立。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.FeasibleFeedback.safe_and_limsup`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackTracking.lean#L42) |
| 适用限制 | 允许正残差，不能单凭此估计保证到达目标。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fb-007"></a>

### FB-007 · 有限维下同时保证安全与渐近跟踪

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint safety and convergence in finite dimensions |
| 来源 | [第 2.5 节式 (2.20)–(2.21)](BookMap.md#step-7) 的项目推论，印刷第 15–16 页 |
| 数学假设 | FB-005 的假设，状态有限维且沿解 $\delta(t,x(t))\to0$。 |
| 数学结论 | 该解全程安全并收敛到 $K$，二次下界由 OCP-011 提供。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.FeasibleFeedback.safe_and_tendsto`](../ILeanSafeAutonomyCBF/Synthesis/FeedbackTracking.lean#L54) |
| 适用限制 | 需要全局解和实际松弛趋零。逐点二次规划最优性不能替代这些假设。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 2.5 节 · 区间、采样与零阶保持

<a id="fnd-011"></a>

### FND-011 · 任意闭区间上的标量保号引理

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of nonnegativity on a translated interval |
| 来源 | [第 2.5 节](BookMap.md#step-7)的区间安全基础引理，项目补充 |
| 数学假设 | $y(a)\ge0$，$y$ 在 $[a,b]$ 上有区间内导数，且所有 $y(t)<0$ 的点都有 $y'(t)\ge0$。 |
| 数学结论 | 对所有 $t\in[a,b]$ 有 $y(t)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.nonneg_of_deriv_nonneg_of_neg_on`](../ILeanSafeAutonomyCBF/Foundations/Nonnegative.lean#L18) |
| 适用限制 | 符号条件必须覆盖可能为负的点。取 $a=0$ 得 FND-005。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-005"></a>

### INV-005 · 起点零处两种半轴不变性等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ray invariance at time zero |
| 来源 | [第 2.5 节](BookMap.md#step-7)的区间安全基础引理，项目补充 |
| 数学假设 | 固定向量场 $F$ 和集合 $C$。 |
| 数学结论 | `IsForwardInvariantFrom F C 0` 与 `IsForwardInvariant F C` 等价。 |
| Lean 声明 | [`SafeAutonomyCBF.isForwardInvariantFrom_zero_iff`](../ILeanSafeAutonomyCBF/Invariance/Interval.lean#L32) |
| 适用限制 | 只涉及从零开始的全局解，未包含任意起点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-006"></a>

### INV-006 · 单点区间上的前向不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance on a singleton interval |
| 来源 | [第 2.5 节](BookMap.md#step-7)的区间安全基础引理，项目补充 |
| 数学假设 | 任意 $F,C,a$。 |
| 数学结论 | 区间 $[a,a]$ 上的前向不变性恒成立。 |
| Lean 声明 | [`SafeAutonomyCBF.isForwardInvariantOn_self`](../ILeanSafeAutonomyCBF/Invariance/Interval.lean#L36) |
| 适用限制 | 只用初值，不能推出正时长的结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-007"></a>

### INV-007 · 限制一条已知安全的区间解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction of a safe solution |
| 来源 | [第 2.5 节](BookMap.md#step-7)的区间安全基础引理，项目补充 |
| 数学假设 | 在 $[a,b]$ 上前向不变，给定该区间从安全初值出发的解及子区间 $[c,d]$。 |
| 数学结论 | 同一解在子区间仍为解且保持安全。 |
| Lean 声明 | [`SafeAutonomyCBF.IsForwardInvariantOn.restrict_solution`](../ILeanSafeAutonomyCBF/Invariance/Interval.lean#L42) |
| 适用限制 | 不量化以 $c$ 为新起点的其他解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-008"></a>

### INV-008 · 同一向量场的相邻区间不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joining invariance for a fixed field |
| 来源 | [第 2.5 节](BookMap.md#step-7)的区间安全基础引理，项目补充 |
| 数学假设 | $a\le b\le c$，同一个 $F,C$ 在 $[a,b]$ 和 $[b,c]$ 上均前向不变。 |
| 数学结论 | $C$ 在 $[a,c]$ 上前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.IsForwardInvariantOn.trans`](../ILeanSafeAutonomyCBF/Invariance/Interval.lean#L49) |
| 适用限制 | 沿同一条解限制。切换向量场时改用 SD-016。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-009"></a>

### INV-009 · 由所有有限区间推出半轴不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ray invariance from finite intervals |
| 来源 | [第 2.5 节](BookMap.md#step-7)的区间安全基础引理，项目补充 |
| 数学假设 | 固定起点 $a$，对每个 $b\ge a$ 有 $[a,b]$ 上的不变性。 |
| 数学结论 | 对从 $a$ 出发的全部半轴解前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.isForwardInvariantFrom_of_forall_on`](../ILeanSafeAutonomyCBF/Invariance/Interval.lean#L60) |
| 适用限制 | 不构造半轴解，反向推广见 INV-010。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-010"></a>

### INV-010 · 有延拓时从半轴回到闭区间

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Interval invariance given extension |
| 来源 | [第 2.5 节](BookMap.md#step-7)的区间安全基础引理，项目补充 |
| 数学假设 | 从 $a$ 起半轴不变，每条安全初值的 $[a,b]$ 解都与某条半轴解在该区间一致。 |
| 数学结论 | $C$ 在 $[a,b]$ 上前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.IsForwardInvariantFrom.on_of_extension`](../ILeanSafeAutonomyCBF/Invariance/Interval.lean#L67) |
| 适用限制 | [反例十六](Assumptions.md#case-16)说明去掉延拓条件后可能失败。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-006"></a>

### CBF-006 · 沿给定区间解的 CBF 安全判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Barrier inequality along a closed interval solution |
| 来源 | [第 2.5 节](BookMap.md#step-7)的区间安全基础引理，项目补充 |
| 数学假设 | 给定 $[a,c]$ 上的解，初值安全，$b$ 一阶连续可微，$\alpha(r)\le0$ 对 $r<0$ 成立，实际输入沿整段满足 CBF 行。 |
| 数学结论 | 解在整段留在 $\{b\ge0\}$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsSolutionOn.safe_of_cbf`](../ILeanSafeAutonomyCBF/CBF/Interval.lean#L26) |
| 适用限制 | 独立于最优性和输入界。只在采样点检验不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-001"></a>

### SD-001 · 正周期采样时刻趋于无穷

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Divergence of a periodic schedule |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | $t_n=a+nh$，$h>0$。 |
| 数学结论 | $t_n\to+\infty$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.periodic_tendsto`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L32) |
| 适用限制 | 只保证时间覆盖，不含安全性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-002"></a>

### SD-002 · 半开区间确定活动段索引

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Index of the active hold |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 严格递增的采样时刻，$t\in[t_n,t_{n+1})$。 |
| 数学结论 | `τ.index t = n`。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.index_eq`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L52) |
| 适用限制 | 右端点属于下一输入段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-003"></a>

### SD-003 · 每个后续时刻都有活动段

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of an active segment |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | $t_n\to+\infty$ 且 $t\ge t_0$。 |
| 数学结论 | 若 $i$ 为活动索引，则 $t_i\le t<t_{i+1}$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.mem_active`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L61) |
| 适用限制 | 未覆盖的时刻不能使用该结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-004"></a>

### SD-004 · 发散时刻列覆盖半轴

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Time coverage by a divergent schedule |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 严格递增的采样时刻趋于正无穷。 |
| 数学结论 | $[t_0,\infty)$ 中每一点都处于某个闭段内。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.covers_of_tendsto`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L72) |
| 适用限制 | 共享端点可以同时属于两个闭段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-005"></a>

### SD-005 · 半轴覆盖与采样时刻发散等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ray coverage iff the sampling times diverge |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 用自然数索引的严格递增实数时刻列，每一段都以有限时刻结束。 |
| 数学结论 | 闭段覆盖 $[t_0,\infty)$ 当且仅当 $t_n\to+\infty$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.covers_ray_iff`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L79) |
| 适用限制 | 严格递增本身不够，见[反例十九](Assumptions.md#case-19)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-006"></a>

### SD-006 · 零阶保持在半开区间上为常量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Constant input during a hold |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 给定命令序列 $u$ 和 $t_n\le t<t_{n+1}$。 |
| 数学结论 | 保持信号在 $t$ 处等于 $u_n$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.hold_eq`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L90) |
| 适用限制 | 此处不假设输入来自反馈或优化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-007"></a>

### SD-007 · 切换点立即采用新命令

| 属性 | 内容 |
| --- | --- |
| 英文名称 | New command at a sampling instant |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 任意命令序列与索引 $n$。 |
| 数学结论 | 保持信号在 $t_n$ 处等于 $u_n$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.hold_tick`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L95) |
| 适用限制 | 命令可以跳变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-008"></a>

### SD-008 · 零阶保持使用最近一次采样状态

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feedback evaluated at the last sample |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | `IsSampledFeedback` 成立，$t\in[t_n,t_{n+1})$。 |
| 数学结论 | 实际命令等于 $k(t_n,x(t_n))$，其中 $x$ 是拼接状态。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsSampledFeedback.hold_eq`](../ILeanSafeAutonomyCBF/SampledData/Schedule.lean#L110) |
| 适用限制 | 不等同于连续更新的 $k(t,x(t))$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-009"></a>

### SD-009 · 有限前缀包含最后一个端点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed coverage of a finite prefix |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | $t_0\le t\le t_{N+1}$。 |
| 数学结论 | 存在 $i\le N$ 使得 $t\in[t_i,t_{i+1}]$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.cover_prefix`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L22) |
| 适用限制 | 不要求整个时刻列发散。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-010"></a>

### SD-010 · 有限段安全传递到末端

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety through the last endpoint of a finite prefix |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 首段初值安全，前 $N+1$ 段各自从安全起点保持安全，每段末值与下一段初值衔接。 |
| 数学结论 | 拼接状态在 $[t_0,t_{N+1}]$ 全程安全。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.safe_prefix`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L59) |
| 适用限制 | 需要最后的状态衔接，不要求末端之后存在解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-011"></a>

### SD-011 · 拼接状态在闭段上与原段一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Agreement with both endpoint traces |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 已给定各段解与相邻状态衔接，$t\in[t_n,t_{n+1}]$。 |
| 数学结论 | 拼接状态在 $t$ 处等于 $x_n(t)$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsExecution.stitch_eq`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L76) |
| 适用限制 | 端点相等针对状态，未要求命令或导数相等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-012"></a>

### SD-012 · 拼接状态保留各段闭区间方程

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Segment equations of the stitched state |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 给定 `IsExecution` 和段号 $n$。 |
| 数学结论 | 拼接状态在 $[t_n,t_{n+1}]$ 上满足第 $n$ 段方程。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsExecution.solution_stitch`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L81) |
| 适用限制 | 在右端点采用该段的左导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-013"></a>

### SD-013 · 有限前缀上的状态连续性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of a finite concatenation |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 每段是闭区间解且相邻状态一致。 |
| 数学结论 | 拼接状态在 $[t_0,t_{N+1}]$ 上连续。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsExecution.continuousOn_prefix`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L88) |
| 适用限制 | 不推出在拼接点双侧可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-014"></a>

### SD-014 · 发散时刻列下的半轴连续性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of a stitched execution on the ray |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 给定 `IsExecution` 且 $t_n\to+\infty$。 |
| 数学结论 | 拼接状态在 $[t_0,\infty)$ 连续。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsExecution.continuousOn_of_tendsto`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L100) |
| 适用限制 | 允许输入和导数跳变，见[切换测试](../Tests/SampledData.lean)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-015"></a>

### SD-015 · 沿实际分段解传递安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety from conditional certificates on actual pieces |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 首段初值安全，`IsExecution` 成立，闭段覆盖 $I$，各段在起点安全时整段安全。 |
| 数学结论 | 拼接状态在 $I$ 上安全。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsExecution.safe_of_step`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L109) |
| 适用限制 | 每段证书只针对给定执行，但需覆盖到目标段为止的全部前段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-016"></a>

### SD-016 · 由逐段前向不变性推出全程安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global safety from interval invariance |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 给定 `IsExecution`，首段初值安全，各闭段覆盖 $I$，每段向量场对同一安全集在该段前向不变。 |
| 数学结论 | 拼接状态在 $I$ 上安全。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsExecution.safe_of_invariant`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L119) |
| 适用限制 | 不构造各段解，若切换安全集还需另证集合间的传递。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-017"></a>

### SD-017 · 半轴安全等价于所有闭段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ray safety iff all segments are safe |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 给定 `IsExecution` 和趋于正无穷的采样时刻列。 |
| 数学结论 | 从 $t_0$ 起全程安全当且仅当每段在自己的闭区间上安全。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsExecution.safe_iff_of_tendsto`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L126) |
| 适用限制 | 只检查端点不够，见[反例十八](Assumptions.md#case-18)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-018"></a>

### SD-018 · 实际保持信号的半开区间方程

| 属性 | 内容 |
| --- | --- |
| 英文名称 | ODE under the held command |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 给定控制仿射系统上的 `IsHeldExecution` 与段号 $n$。 |
| 数学结论 | 拼接状态在 $[t_n,t_{n+1})$ 上满足以实际保持信号为输入的方程。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.solution_hold`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L145) |
| 适用限制 | 右端输入已经切换，上一段闭区间方程另见 SD-012。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-019"></a>

### SD-019 · 从整段 CBF 行得到采样间安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety from a held barrier certificate |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 给定合法保持执行、首段初值安全、时间覆盖、光滑障碍和负值处非正的 $\alpha$，每当段初安全，冻结输入下的整段 CBF 行非负。 |
| 数学结论 | 拼接状态在被覆盖的时间集内安全。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.safe_of_cbf`](../ILeanSafeAutonomyCBF/Synthesis/HeldCBF.lean#L29) |
| 适用限制 | 充分条件。须用当段命令检验至右端，不能只检查采样时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-020"></a>

### SD-020 · 以采样裕度补偿保持期间的 CBF 行下降

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sample margin against a certified row drop |
| 来源 | [第 2.5 节](BookMap.md#step-7)式 (2.21) 的采样执行分析，项目补充 |
| 数学假设 | 沿用 SD-019 的执行、初值、覆盖与函数条件。每段从安全初值出发时，行值下降至多 $L_n(t-t_n)$，初始行值至少 $L_n(t_{n+1}-t_n)$，$L_n\ge0$。 |
| 数学结论 | 实际保持行在整段非负，故拼接状态在目标时间集内安全。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.safe_of_margin`](../ILeanSafeAutonomyCBF/Synthesis/HeldCBF.lean#L40) |
| 适用限制 | 下降界须独立证明，逐点可行性本身不给出下降界。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 2.5 节 · 有限分段执行与经典 OCP

这里采用[有限前缀约定](Assumptions.md#piecewise)。末段编号为 $N$，共 $N+1$ 段，$t_i$ 是第 $i$ 个采样时刻。OCP 的首末时刻是 $0,T$。$L$、$w$ 和 $K$ 分别对应运行代价、权重和目标。分段约束与代价可积性分开检验。

<a id="sd-021"></a>

### SD-021 · 有限前缀的活动段取值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Active trace on a finite prefix |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，采样执行的推论 |
| 数学假设 | 时刻列严格递增，$i\le N$ 且 $t\in[t_i,t_{i+1})$。 |
| 数学结论 | 拼接函数在 $t$ 的值为 $x_i(t)$，包括新段的起点。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.prefixStitch_eq`](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L31) |
| 适用限制 | 可用于状态、控制和松弛。终点见 [SD-022](#sd-022)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-022"></a>

### SD-022 · 有限时域终点取最后一段

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Final trace at the horizon |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，采样执行的推论 |
| 数学假设 | $N$ 是末段编号，时刻列严格递增。 |
| 数学结论 | 在 $t_{N+1}$ 读取 $x_N(t_{N+1})$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.prefixStitch_end`](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L36) |
| 适用限制 | 不读取第 $N+1$ 段的轨迹或输入，不保证时域外的行为。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-023"></a>

### SD-023 · 有限前缀的逐段可积判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integrability on a finite prefix |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，采样执行的推论 |
| 数学假设 | $g$ 为实函数，使用实数上的体积测度。 |
| 数学结论 | $g$ 在 $[t_0,t_{N+1}]$ 可积当且仅当在每个 $[t_i,t_{i+1}]$ 可积，$i\le N$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.integrable_prefix_iff`](../ILeanSafeAutonomyCBF/SampledData/PrefixIntegral.lean#L21) |
| 适用限制 | 同一个函数在各段上的限制。局部输入的处理见 [OCP-022](#ocp-022)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-024"></a>

### SD-024 · 有限前缀上的积分加和

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sum of integrals on a finite prefix |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，采样执行的推论 |
| 数学假设 | 同一实函数在前 $N+1$ 段上分别可积。 |
| 数学结论 | 全程积分等于这些段的积分之和。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.integral_prefix_sum`](../ILeanSafeAutonomyCBF/SampledData/PrefixIntegral.lean#L36) |
| 适用限制 | 仅涉及有限个积分，不含终端罚项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-025"></a>

### SD-025 · 覆盖时刻属于索引选中的半开段

| 属性 | 内容 |
| --- | --- |
| 英文名称 | The selected interval contains every covered time |
| 来源 | [第 3 章](BookMap.md#step-8)第 3.5 节采样执行的时间覆盖补充 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | 严格递增的采样时刻序列覆盖 $I$，且 $t\in I$。 |
| 数学结论 | 令 $n$ 为 `τ.index t`，有 $t_n\le t<t_{n+1}$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.Covers.mem_active`](../ILeanSafeAutonomyCBF/SampledData/Coverage.lean#L24) |
| 适用限制 | 允许有限累积。$I$ 无须为半轴。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-026"></a>

### SD-026 · 覆盖等价于逐时存在唯一活动段

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Coverage exactly when the active interval is unique |
| 来源 | [第 3 章](BookMap.md#step-8)第 3.5 节采样执行的时间覆盖补充 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | 给定严格递增的无限采样序列和任意目标时间集 $I$。 |
| 数学结论 | 所有目标时刻受闭段覆盖，当且仅当每个 $t\in I$ 恰好属于一个 $[t_n,t_{n+1})$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.covers_iff_unique_active`](../ILeanSafeAutonomyCBF/SampledData/Coverage.lean#L39) |
| 适用限制 | 每个采样点都还有后继。有限前缀的末端约定另见 [SD-022](#sd-022)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-027"></a>

### SD-027 · 覆盖域内拼接值与段外延拓无关

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Independence of stitched traces on a covered domain |
| 来源 | [第 3 章](BookMap.md#step-8)第 3.5 节采样执行的时间覆盖补充 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | 采样时钟覆盖 $I$。两族取值于同一类型的轨迹分别在每个对应闭段上相等。 |
| 数学结论 | 两者拼接后在 $I$ 上相等。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.Covers.stitch_eqOn`](../ILeanSafeAutonomyCBF/SampledData/Coverage.lean#L48) |
| 适用限制 | 无需微分方程或端点衔接。结论仅限于覆盖域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-028"></a>

### SD-028 · 标量拼接值不依赖段外延拓的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Coverage characterized by independence of scalar extensions |
| 来源 | [第 3 章](BookMap.md#step-8)第 3.5 节采样执行的时间覆盖补充 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | 固定采样时钟和目标时间集 $I$，量化所有实值分段函数对。 |
| 数学结论 | 覆盖 $I$ 当且仅当任意两族在各自闭段上一致的标量函数拼接后在 $I$ 上一致。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.covers_iff_stitch_eqOn`](../ILeanSafeAutonomyCBF/SampledData/Coverage.lean#L55) |
| 适用限制 | 反向使用所有函数对，单对一致不能推出覆盖。见[反例五十三](Assumptions.md#accumulation-53)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-004"></a>

### DYN-004 · 同一向量场的相邻区间解拼接

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joining solutions of a common field |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，区间解的拼接引理 |
| 数学假设 | $a\le b\le c$，同一路径对同一向量场在 $[a,b]$ 与 $[b,c]$ 上分别是解。 |
| 数学结论 | 该路径在 $[a,c]$ 上是经典解。 |
| Lean 声明 | [`SafeAutonomyCBF.IsSolutionOn.union_Icc`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseClassical.lean#L21) |
| 适用限制 | 公共端点的两侧速度须来自同一向量场。仅状态相接不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-013"></a>

### OCP-013 · 拼接状态在有限闭段上与原段一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Stitched state on each closed piece |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段执行满足 `PiecewiseAdmissible`，$i\le N$，$t\in[t_i,t_{i+1}]$。 |
| 数学结论 | 拼接状态为 $x_i(t)$，包括右端点。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseAdmissible.stitch_eq`](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L85) |
| 适用限制 | 使用状态衔接，输入和松弛无需衔接。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-014"></a>

### OCP-014 · 有限拼接轨迹的逐段方程

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Segment dynamics of the finite stitch |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段执行满足 `PiecewiseAdmissible`，$i\le N$。 |
| 数学结论 | 拼接状态在闭段上满足使用局部输入 $u_i$ 的方程。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseAdmissible.solution_stitch`](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L96) |
| 适用限制 | 段右端的左导数使用本段输入，不能直接替换为下一段的输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-015"></a>

### OCP-015 · 从分段 OCP-CBF 推出分段 OCP 可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Piecewise safety from the barrier rows |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段 OCP-CBF 可行，$b(x_0)\ge0$，对所有 $r<0$ 有 $\alpha(r)\le0$。 |
| 数学结论 | 同一组分段状态和控制满足原问题的分段约束，全程含终点安全。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.PiecewiseFeasible.toOCP`](../ILeanSafeAutonomyCBF/OptimalControl/Piecewise.lean#L107) |
| 适用限制 | 复用 [CBF-006](#cbf-006) 和 [SD-010](#sd-010)。不保证整段经典可行或代价可积。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-016"></a>

### OCP-016 · 实际拼接输入满足输入约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Admissibility of the active control |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段执行满足 `PiecewiseAdmissible`。 |
| 数学结论 | 每个 $t\in[0,T]$ 的实际输入都属于允许集。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseAdmissible.inputs_stitch`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseClassical.lean#L73) |
| 适用限制 | 内部切换点使用新输入，$T$ 使用末段输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-017"></a>

### OCP-017 · 有限分段状态在全时域连续

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of the finite state trajectory |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段执行满足 `PiecewiseAdmissible`。 |
| 数学结论 | 拼接状态在 $[0,T]$ 上连续。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseAdmissible.continuousOn`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseClassical.lean#L78) |
| 适用限制 | 不能由连续性推出可微性，见[反例二十四](Assumptions.md#case-24)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-018"></a>

### OCP-018 · 整段经典可接受性与切换速度匹配等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Classical admissibility iff velocities match |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段执行满足 `PiecewiseAdmissible`，固定同一拼接状态和实际控制。 |
| 数学结论 | 满足原 `Admissible` 当且仅当每次内部切换的左右状态速度相等。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseAdmissible.admissible_iff`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseClassical.lean#L95) |
| 适用限制 | 比较的是动力学产生的速度，两个命令本身可以不同。无内部切换时条件自动成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-019"></a>

### OCP-019 · 将分段原问题见证转为经典可行轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Classical recovery for the original OCP |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段原 OCP 可行，且每个内部切换点的速度匹配。 |
| 数学结论 | 同一拼接状态和输入满足 `P.Feasible`。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseFeasible.toClassical`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseClassical.lean#L140) |
| 适用限制 | 沿用分段版本的全程安全证据，不给出最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-020"></a>

### OCP-020 · 实际拼接输入和松弛满足两行约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Active barrier and relaxed decrease rows |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段 OCP-CBF 可行，$t\in[0,T]$。 |
| 数学结论 | 实际状态、输入和松弛满足该时刻的 CBF 与松弛 CLF 不等式。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.PiecewiseFeasible.rows`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseClassical.lean#L147) |
| 适用限制 | 切换点取新段的数据，两行成立不蕴含状态可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-021"></a>

### OCP-021 · 将分段 OCP-CBF 见证转为经典可行轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Classical recovery for OCP-CBF |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段 OCP-CBF 可行，且每个内部切换点的速度匹配。 |
| 数学结论 | 拼接状态、控制与松弛满足 `D.Feasible`。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.PiecewiseFeasible.toClassical`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseClassical.lean#L156) |
| 适用限制 | 若还需原 OCP 的安全结论，须核对 [OCP-007](#ocp-007) 的附加假设。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-022"></a>

### OCP-022 · 原 OCP 运行代价的逐段可积判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Piecewise integrability of the original cost |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段执行满足 `PiecewiseAdmissible`，运行代价按式 (2.17) 计算。 |
| 数学结论 | 实际控制满足 `P.CostIntegrable` 当且仅当各段的 $L(\lVert u_i(t)\rVert)$ 可积。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseAdmissible.costIntegrable_iff`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseCost.lean#L49) |
| 适用限制 | 按实数上的体积测度积分。有限个端点的取值不影响可积性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-023"></a>

### OCP-023 · 原 OCP 分段代价与唯一终端罚项

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Original cost with one terminal penalty |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段执行满足 `PiecewiseAdmissible`，各段的原运行代价可积。 |
| 数学结论 | 实际原代价为各段运行代价积分之和加 $w\lVert x_N(T)-K\rVert^2$。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseAdmissible.cost_eq_sum`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseCost.lean#L57) |
| 适用限制 | 没有中间时刻的终端罚项，不要求全程为经典解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-024"></a>

### OCP-024 · OCP-CBF 组合被积函数的逐段可积判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Piecewise integrability of the relaxed cost |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段执行满足 `PiecewiseAdmissible`，给定分段松弛 $\delta_i$。 |
| 数学结论 | 实际控制和松弛满足 `D.CostIntegrable` 当且仅当每段的 $L(\lVert u_i(t)\rVert)+w\delta_i(t)^2$ 可积。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseAdmissible.cbfCostIntegrable_iff`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseCost.lean#L67) |
| 适用限制 | 直接检查组合被积函数，不用原问题的可积性代替。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-025"></a>

### OCP-025 · OCP-CBF 分段代价与松弛罚项

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Relaxed cost as a sum over pieces |
| 来源 | [有限分段执行](Assumptions.md#piecewise)，式 (2.17)–(2.20) 的项目扩展 |
| 数学假设 | 分段执行满足 `PiecewiseAdmissible`，各段组合被积函数均可积。 |
| 数学结论 | 实际代价为各段控制与松弛组合代价的积分之和。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseAdmissible.cbfCost_eq_sum`](../ILeanSafeAutonomyCBF/OptimalControl/PiecewiseCost.lean#L77) |
| 适用限制 | 式 (2.20) 不含终端项。两种代价的[数值测试](../Tests/PiecewiseCost.lean#L101)只计算给定见证。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 3 章 · 时间全导数与相对阶

[定义 3.1 的假设与反例](Assumptions.md#relative-degree) · [双积分器](../Examples/DoubleIntegrator.lean) · [沿解求导测试](../Tests/RelativeDegree.lean)

<a id="dyn-005"></a>

### DYN-005 · 时间全导数的分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Splitting the total derivative |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的求导工具 |
| 数学假设 | 时变实值输出 $b$ 在 $(t,z)$ 处联合可微，给定速度场 $F$。 |
| 数学结论 | $D b(t,z)(1,F(t,z))=\partial_t b(t,z)+D_x b(t,z)F(t,z)$。 |
| Lean 声明 | [`SafeAutonomyCBF.totalDerivative_eq`](../ILeanSafeAutonomyCBF/Dynamics/TotalDerivative.lean#L25) |
| 适用限制 | 联合可微性须单独核实。等式在给定点成立，未断言解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-006"></a>

### DYN-006 · 时变输出沿解的导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Time derivative of an output along a solution |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的求导工具 |
| 数学假设 | $x$ 是 $F$ 在时间集 $T$ 上的解，$t\in T$，$b$ 在 $(t,x(t))$ 可微。 |
| 数学结论 | $s\mapsto b(s,x(s))$ 在 $t$ 沿 $T$ 的导数可取时间全导数。 |
| Lean 声明 | [`SafeAutonomyCBF.IsSolutionOn.hasDerivWithinAt_totalDerivative`](../ILeanSafeAutonomyCBF/Dynamics/TotalDerivative.lean#L44) |
| 适用限制 | 结论为域内导数关系，时间集上导数未必唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-007"></a>

### DYN-007 · 控制仿射系统的状态输出沿解求导

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State output derivative under feedback |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的求导工具 |
| 数学假设 | $x$ 是反馈 $k$ 下的闭环解，$t\in T$，$b$ 在 $x(t)$ 可微。 |
| 数学结论 | $b\circ x$ 在 $t$ 沿 $T$ 的导数可取 $L_f b(x(t))+L_g b(x(t))k(t,x(t))$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hasDerivWithinAt_output`](../ILeanSafeAutonomyCBF/Dynamics/TotalDerivative.lean#L56) |
| 适用限制 | 使用给定解的实际输入。未推出输入满足约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-001"></a>

### RD-001 · 漂移 Lie 导数的零阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zeroth drift iterate |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 |
| 数学假设 | 给定控制仿射系统与状态输出 $b$。 |
| 数学结论 | $L_f^0 b=b$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.iteratedLieF_zero`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L35) |
| 适用限制 | 递推起点。此处的零阶不代表相对阶可以为零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-002"></a>

### RD-002 · 漂移 Lie 导数的递推

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Successor drift iterate |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 |
| 数学假设 | 给定状态输出 $b$ 与自然数 $i$。 |
| 数学结论 | $L_f^{i+1}b=L_f(L_f^i b)$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.iteratedLieF_succ`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L38) |
| 适用限制 | 这是算子的展开式。用作实际导数时仍须验证可微性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-003"></a>

### RD-003 · 输入系数非零与输入依赖性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonzero input row and input dependence |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 |
| 数学假设 | 固定系统、状态 $z$ 与输出 $b$。 |
| 数学结论 | $L_g b(z)\ne 0$ 当且仅当存在两个输入使 $L_f b(z)+L_g b(z)u$ 取不同值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.lieG_ne_zero_iff_exists_inputs`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L53) |
| 适用限制 | 见证取自整个输入空间，未必都在允许输入集中，见[反例三十三](Assumptions.md#restricted-inputs)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-004"></a>

### RD-004 · 一阶相对阶的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Relative degree one criterion |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 |
| 数学假设 | 给定系统、状态输出 $b$ 和状态集 $D$。 |
| 数学结论 | 相对阶为一当且仅当 $D$ 非空，且逐点有 $b$ 可微和 $L_g b\ne0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hasRelativeDegreeOn_one_iff`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L64) |
| 适用限制 | 可微性在环境空间判断。输入系数只在部分状态非零还不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-005"></a>

### RD-005 · 相对阶限制到非空子集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction to a nonempty subset |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 |
| 数学假设 | $b$ 在 $D$ 上相对阶为 $m$，$\varnothing\ne D'\subseteq D$。 |
| 数学结论 | $b$ 在 $D'$ 上相对阶仍为 $m$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.mono`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L81) |
| 适用限制 | 不能反推更大集合也有相同相对阶。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-006"></a>

### RD-006 · 输入首次出现的阶次

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First nonzero input row |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 · 覆盖 [定义 3.1](Chapter3Coverage.md#def-3-1) |
| 数学假设 | $b$ 在 $D$ 上相对阶为 $m$，$z\in D$，$i<m$。 |
| 数学结论 | $L_gL_f^i b(z)\ne0$ 当且仅当 $i+1=m$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.input_ne_zero_iff`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L87) |
| 适用限制 | 只刻画前 $m$ 次求导的输入系数，不规定更高阶。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-007"></a>

### RD-007 · 相交区域的相对阶相等

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Agreement on intersecting regions |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 |
| 数学假设 | 同一系统与输出在 $D,D'$ 上的相对阶分别为 $m,n$，给定两集合公共点。 |
| 数学结论 | $m=n$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.unique_of_mem`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L98) |
| 适用限制 | 不要求交集是开集。对不相交的集合不作结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-008"></a>

### RD-008 · 同一区域的相对阶唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of relative degree |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 · 覆盖 [定义 3.1](Chapter3Coverage.md#def-3-1) |
| 数学假设 | 同一系统与输出在同一集合上分别有相对阶 $m,n$。 |
| 数学结论 | $m=n$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.unique`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L108) |
| 适用限制 | 非空性来自定义。唯一性不保证存在性，见[反例三十一](Assumptions.md#no-finite-degree)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-009"></a>

### RD-009 · 低阶漂移项沿解求导

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative of a lower drift iterate |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 |
| 数学假设 | 相对阶为 $m$，给定闭环解，$t\in T$，$x(t)\in D$，$i+1<m$。 |
| 数学结论 | $L_f^i b\circ x$ 在 $t$ 沿 $T$ 的导数可取 $L_f^{i+1}b(x(t))$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.hasDerivWithinAt_lower`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L116) |
| 适用限制 | 只对当前漂移项求一次导数。实际输出的多次求导见 [RD-011](#rd-011)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-010"></a>

### RD-010 · 末个漂移项沿解求导

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative of the last drift iterate |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 |
| 数学假设 | 相对阶为 $m$，给定反馈 $k$ 的闭环解，$t\in T$，$x(t)\in D$。 |
| 数学结论 | $L_f^{m-1} b\circ x$ 在 $t$ 沿 $T$ 的导数可取 $L_f^m b(x(t))+L_gL_f^{m-1}b(x(t))k(t,x(t))$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.hasDerivWithinAt_leading`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L125) |
| 适用限制 | 此处求导对象是漂移项。单点判据不足以直接识别输出的第 $m$ 阶导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-011"></a>

### RD-011 · 输出沿解的低阶导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower output derivatives along a solution |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 |
| 数学假设 | 相对阶为 $m$，给定闭环解，$x(T)\subseteq D$，时间集满足 $\mathrm{UniqueDiffOn}$，$i<m$。 |
| 数学结论 | 在 $T$ 上，$b\circ x$ 的第 $i$ 阶域内导数等于 $L_f^i b\circ x$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.iteratedDerivWithin_eq`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L135) |
| 适用限制 | 轨迹在所取时间集内都须满足区域条件。含 $i=0$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-012"></a>

### RD-012 · 输出沿解的第 m 阶导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Leading output derivative along a solution |
| 来源 | [定义 3.1](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页）的项目推论 · 覆盖 [定义 3.1](Chapter3Coverage.md#def-3-1) |
| 数学假设 | 相对阶为 $m$，给定反馈 $k$ 的闭环解，$x(T)\subseteq D$，时间集满足 $\mathrm{UniqueDiffOn}$，$t\in T$。 |
| 数学结论 | $b\circ x$ 在 $t$ 沿 $T$ 的第 $m$ 阶导数为 $L_f^m b(x(t))+L_gL_f^{m-1}b(x(t))k(t,x(t))$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.iteratedDerivWithin_leading`](../ILeanSafeAutonomyCBF/Dynamics/RelativeDegree.lean#L152) |
| 适用限制 | 无需对控制律求导。不能只验证 $x(t)\in D$，见[反例三十二](Assumptions.md#isolated-degree)。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 3 章 · 解的存在时间与安全延拓

<a id="dyn-013"></a>

### DYN-013 · 零时刻前向完备性与原接口一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward completeness at zero |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 给定时变向量场 F。 |
| 数学结论 | 在时刻零对所有初始状态要求半轴解存在，等价于原有 IsForwardComplete。 |
| Lean 声明 | [`SafeAutonomyCBF.isForwardCompleteFrom_zero_iff`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L36) |
| 适用限制 | 仅对齐时间原点。时变场在其他时刻重新出发要另查存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-014"></a>

### DYN-014 · 同一路径的半轴解与全部有限前缀

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ray solution via all finite prefixes |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 给定同一个场、起点 a 和固定路径 x。 |
| 数学结论 | x 是从 a 起的半轴解，当且仅当对每个 d ≥ a，它在闭区间 [a,d] 上都是解。 |
| Lean 声明 | [`SafeAutonomyCBF.isSolutionFrom_iff_forall_on`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L40) |
| 适用限制 | 各区间单独存在一条解不足以直接使用本定理，须先取得相容的路径。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-015"></a>

### DYN-015 · 重叠闭时间集上的解拼接

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Gluing solutions over closed time sets |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 两条路径分别在两个闭时间集上解同一方程，且在交集上相等。 |
| 数学结论 | 存在一条解定义在两个时间集的并集上，并分别与原路径一致。 |
| Lean 声明 | [`SafeAutonomyCBF.IsSolutionOn.exists_union`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L53) |
| 适用限制 | 重叠处两个导数来自同一向量场。未处理切换向量场的导数跳变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-016"></a>

### DYN-016 · 给定有限段的半轴延拓充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact endpoint criterion for continuation |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | a ≤ d，已给出 F 在 [a,d] 上的一条解 x。 |
| 数学结论 | 存在从 a 起且在整个区间与 x 相同的半轴解，当且仅当从时刻 d 的状态 x(d) 有半轴解。 |
| Lean 声明 | [`SafeAutonomyCBF.IsSolutionOn.exists_extension_iff`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L84) |
| 适用限制 | 无需唯一性。只在初始点另找一条解不能保证与给定路径相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-017"></a>

### DYN-017 · 统一正步长蕴含前向完备性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward completeness from a uniform lifetime |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 存在固定 δ > 0。对每个 t ≥ a 和每个初态，均有从 t 到 t+δ 的闭区间解。 |
| 数学结论 | 从 a 出发的任意初始状态都有半轴解。每次沿已取路径的末状态继续，得到相容前缀。 |
| Lean 声明 | [`SafeAutonomyCBF.isForwardCompleteFrom_of_uniform_step`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L163) |
| 适用限制 | 充分条件。逐点局部存在没有提供统一正步长。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-018"></a>

### DYN-018 · 时间连续与统一状态 Lipschitz 界保证前向完备

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global existence under a uniform state Lipschitz bound |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 实赋范空间完备。闭环场在每个固定状态处对时间在 [a,∞) 上连续，且对状态全局 Lipschitz，常数 K 对所有 t ≥ a 一致。 |
| 数学结论 | 对所有初态成立前向完备性。用 Picard–Lindelöf 定理逐段得到长度 1/(K+1) 的解，再应用 [DYN-017](#dyn-017)。 |
| Lean 声明 | [`SafeAutonomyCBF.isForwardCompleteFrom_of_lipschitz`](../ILeanSafeAutonomyCBF/Dynamics/GlobalExistence.lean#L29) |
| 适用限制 | 充分条件。局部光滑性不能替代统一全局界，见[反例四十九](Assumptions.md#finite-escape-49)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-023"></a>

### INV-023 · 常值集合族的有限段不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Interval invariance of constant set families |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 给定向量场、闭区间与固定集合。 |
| 数学结论 | 时变集合族取常值时，有限段谓词等价于原有 IsForwardInvariantOn。 |
| Lean 声明 | [`SafeAutonomyCBF.isTimeVaryingInvariantOn_const_iff`](../ILeanSafeAutonomyCBF/Invariance/SafeExistence.lean#L30) |
| 适用限制 | 不包含初值问题的解存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-024"></a>

### INV-024 · 从全部有限段保持推得半轴不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ray invariance from all closed prefixes |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 对每个 d ≥ a，所有从 C(a) 出发的 [a,d] 区间解都逐时留在 C(t)。 |
| 数学结论 | 对任何已有的半轴解，同样的保持结论成立。 |
| Lean 声明 | [`SafeAutonomyCBF.isTimeVaryingInvariantFrom_of_forall_on`](../ILeanSafeAutonomyCBF/Invariance/SafeExistence.lean#L34) |
| 适用限制 | 不能据此构造一条解。参见[反例四十九](Assumptions.md#finite-escape-49)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-025"></a>

### INV-025 · 指定初值的时变安全解存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safe ray from the specified initial state |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 集合族从 a 起不变，指定 z 属于 C(a)，从同一 (a,z) 存在 F 的半轴解。 |
| 数学结论 | 存在一条从 z 出发的半轴解，所有 t ≥ a 都在 C(t) 内。 |
| Lean 声明 | [`SafeAutonomyCBF.IsTimeVaryingInvariantFrom.exists_safe_solution`](../ILeanSafeAutonomyCBF/Invariance/SafeExistence.lean#L40) |
| 适用限制 | 只需该初值的存在见证。若只知其他初值有解，则不能调用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-026"></a>

### INV-026 · 保留整个前缀的安全延拓

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safe continuation preserving the entire prefix |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 从 a 起时变不变，a ≤ d，已知区间解从 C(a) 出发，能从其实际终点 (d,x(d)) 再取半轴解。 |
| 数学结论 | 存在一条在整个 [a,d] 上与原解相同且在半轴上逐时安全的解。 |
| Lean 声明 | [`SafeAutonomyCBF.IsTimeVaryingInvariantFrom.exists_safe_extension`](../ILeanSafeAutonomyCBF/Invariance/SafeExistence.lean#L48) |
| 适用限制 | 要求同一场。对所给前缀不需要解唯一或提前假设末状态安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-027"></a>

### INV-027 · 可从末状态继续求解时的区间不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-interval invariance from endpoint restarts |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 从 a 起时变不变，a ≤ d。每个合格起点的区间解在其实际终点都有半轴解。 |
| 数学结论 | 所有这些区间解在 [a,d] 上逐时安全。 |
| Lean 声明 | [`SafeAutonomyCBF.IsTimeVaryingInvariantFrom.on_of_restart`](../ILeanSafeAutonomyCBF/Invariance/SafeExistence.lean#L57) |
| 适用限制 | 存在条件只涉及这些解的末状态，不能在核实延拓前就假定这些末状态均已安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-028"></a>

### INV-028 · 各时刻完备时半轴与有限段保持等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ray and interval invariance under restart completeness |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.1–3.3 的公共前提与项目补充 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 对每个 d ≥ a，F 从 d 的任意状态出发都有半轴解。 |
| 数学结论 | 从 a 起的时变不变性等价于对每个 d ≥ a 的闭区间不变性。 |
| Lean 声明 | [`SafeAutonomyCBF.isTimeVaryingInvariantFrom_iff_forall_on_of_complete`](../ILeanSafeAutonomyCBF/Invariance/SafeExistence.lean#L68) |
| 适用限制 | 这是保证等价的充分假设。单个前缀的延拓可改用 [DYN-016](#dyn-016)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-031"></a>

### IHOCBF-031 · 有限段上的双侧辅助交集保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Auxiliary bounds on an existing closed segment |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.3（印刷第 27 页，PDF 第 44 页）的有限段推论 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 证书从 a 有效，区间起点 t ≥ a，各辅助链满足保号与初值条件。给定实际区间解，每时刻同一辅助控制满足所有双侧行及输入域。 |
| 数学结论 | 该解在所给区间内始终属于全部辅助链的交集。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.HasChains.stays_on`](../ILeanSafeAutonomyCBF/HOCBF/Interval.lean#L26) |
| 适用限制 | 只检验给定区间。未推出到达右端点以后的解存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-032"></a>

### IHOCBF-032 · 有限段上的增广主链与辅助链联合保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint iHOCBF safety on a finite segment |
| 来源 | [第 3 章](BookMap.md#step-8)定理 3.3（印刷第 27 页，PDF 第 44 页）的有限段推论 · 覆盖 [解的存在与延拓](Chapter3Coverage.md#continuation) |
| 数学假设 | 固定 iHOCBF 证书、主链和辅助链负值侧保号。给定从证书有效期内起始的增广区间解，初态属于联合交集，沿段实际决策满足主行和所有辅助条件。 |
| 数学结论 | 这条增广解在给定闭区间内始终属于联合交集。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.IsIHOCBFWith.stays_on`](../ILeanSafeAutonomyCBF/HOCBF/Interval.lean#L43) |
| 适用限制 | 条件作用于同一决策和同一解。无需预设半轴解，未推出延拓或所有原解的提升。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 3 章 · 高阶障碍函数与时变前向不变性

以下用 $C(t)$ 表示式 (3.4) 的集合交。HOBF 证书指固定同一组增益的 `IsHOBFWith`。定理 3.1 按[适用条件](Assumptions.md#hobf)分别登记。只要求式 (3.5) 在交集中成立的无条件推断已有[反例](../Tests/Counterexamples/HOBF.lean#L219)。

<a id="fnd-012"></a>

### FND-012 · 扩展 K 类在负半轴上的符号

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sign of an extended class K gain |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），项目基础引理 |
| 数学假设 | $\alpha$ 属于区间 $[-b,a)$ 上的扩展 K 类，$-b\le s\le0$。 |
| 数学结论 | $\alpha(s)\le0$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsExtendedClassK.nonpos_of_nonpos`](../ILeanSafeAutonomyCBF/Foundations/Comparison.lean#L18) |
| 适用限制 | 区间左端点可取等号。普通 K 类在负半轴上没有这一保证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-013"></a>

### FND-013 · 只在负值处比较的标量保号引理

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Scalar comparison on the negative set |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），项目基础引理 |
| 数学假设 | 在 $[a,d]$ 上 $y'=u-\alpha(y)$，$y(a)\ge0$。只要 $y<0$ 就有 $\alpha(y)\le0$ 和 $u\ge0$。 |
| 数学结论 | 整个闭区间内 $y\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.nonneg_of_forcing_nonneg_on_neg`](../ILeanSafeAutonomyCBF/Foundations/Comparison.lean#L25) |
| 适用限制 | 检验范围包含假想的负值段。仅在 $y\ge0$ 时约束 $u$ 不能直接使用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-018"></a>

### INV-018 · 常值时变集合与固定集合的等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Constant families and fixed sets |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），项目基础引理 |
| 数学假设 | 给定向量场、集合 $S$ 和起始时刻 $a$。 |
| 数学结论 | 常值族 $C(t)=S$ 的时变不变性等价于从 $a$ 开始的固定集合不变性。 |
| Lean 声明 | [`SafeAutonomyCBF.isTimeVaryingInvariantFrom_const_iff`](../ILeanSafeAutonomyCBF/Invariance/TimeVarying.lean#L25) |
| 适用限制 | 两个谓词均量化同一时间半轴上的已有解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-019"></a>

### INV-019 · 时变集合的二元交

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Intersection of two invariant families |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），项目基础引理 |
| 数学假设 | 同一向量场与起始时刻下，集合族 $C,D$ 各自前向不变。 |
| 数学结论 | $t\mapsto C(t)\cap D(t)$ 前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.IsTimeVaryingInvariantFrom.inter`](../ILeanSafeAutonomyCBF/Invariance/TimeVarying.lean#L29) |
| 适用限制 | 从交集不变不能直接断言每个集合分别不变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-020"></a>

### INV-020 · 时变集合的任意交

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Arbitrary intersection of invariant families |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），项目基础引理 |
| 数学假设 | 给定一族时变集合，对同一向量场与起始时刻分别不变。 |
| 数学结论 | 逐时取所有集合的交仍然前向不变，包括空指标族。 |
| Lean 声明 | [`SafeAutonomyCBF.IsTimeVaryingInvariantFrom.iInter`](../ILeanSafeAutonomyCBF/Invariance/TimeVarying.lean#L37) |
| 适用限制 | 要求同一条解可使用全部前提。不同动力学的结论不能直接合并。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-021"></a>

### INV-021 · 闭时间集上的右侧局部保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Propagation by right-local persistence |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），项目基础引理 |
| 数学假设 | $a\le d$，$P(a)$ 成立，$[a,d]$ 内满足 $P$ 的时刻构成闭集。每个早于 $d$ 的满足点都能向右保持一段正时长。 |
| 数学结论 | $P(d)$ 成立。 |
| Lean 声明 | [`SafeAutonomyCBF.mem_of_closed_of_right_local`](../ILeanSafeAutonomyCBF/Invariance/TimeVarying.lean#L45) |
| 适用限制 | 右侧保持时间可随点变化，无须统一步长。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="inv-022"></a>

### INV-022 · 时变前向不变性与右侧局部保持等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local characterization of time-varying invariance |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），项目基础引理 |
| 数学假设 | 对每条从初始集合出发的解，每个有限时间前缀内的成员时刻集均闭。 |
| 数学结论 | 集合族不变当且仅当沿这些解，每次处于集合内都能向右保持一段正时长。 |
| Lean 声明 | [`SafeAutonomyCBF.isTimeVaryingInvariantFrom_iff_right_local`](../ILeanSafeAutonomyCBF/Invariance/TimeVarying.lean#L60) |
| 适用限制 | 只检验指定初始时刻和初始集合所对应的解，不包含任意重启。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-001"></a>

### HOBF-001 · 末个受约束层为负时的递推保号

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Chain comparison on the negative set |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），式 (3.3) 的标量递推引理 |
| 数学假设 | 在闭区间上逐层满足 $y_i'=y_{i+1}-\alpha_{i+1}(y_i)$，$i<m$ 各层初值非负，负值处相应增益非正。当 $y_{m-1}<0$ 时 $y_m\ge0$。 |
| 数学结论 | 所有 $i<m$ 的层都在区间内非负。 |
| Lean 声明 | [`SafeAutonomyCBF.hobf_chain_nonneg_of_top_on_neg`](../ILeanSafeAutonomyCBF/HOCBF/Chain.lean#L23) |
| 适用限制 | 条件涉及交集之外可能出现的负值，不能从式 (3.5) 直接取得。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-002"></a>

### HOBF-002 · 整段最高阶非负时的逐层保号

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegativity down a finite chain |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），式 (3.3) 的标量递推引理 |
| 数学假设 | 闭区间上有 $m$ 层递推导数关系，每个 $i<m$ 的层初值非负且负值处增益非正，整段 $y_m\ge0$。 |
| 数学结论 | 由最高阶依次得到 $y_{m-1},\ldots,y_0\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.hobf_chain_nonneg`](../ILeanSafeAutonomyCBF/HOCBF/Chain.lean#L46) |
| 适用限制 | 不要求 $y_m$ 可微。只给初始输出非负不够，见[反例三十五](Assumptions.md#hobf-initial)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-003"></a>

### HOBF-003 · HOBF 递推的起点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Initial HOBF level |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定义 3.2 与式 (3.3)–(3.5) |
| 数学假设 | 给定向量场、输出和增益序列。 |
| 数学结论 | $\psi_0=b$。 |
| Lean 声明 | [`SafeAutonomyCBF.hobfPsi_zero`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L66) |
| 适用限制 | 零阶是递推起点，定义 3.2 另要求 $m>0$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-004"></a>

### HOBF-004 · HOBF 的单步递推

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One step of the HOBF recursion |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定义 3.2 与式 (3.3)–(3.5) · 覆盖 [式 (3.3)](Chapter3Coverage.md#eq-3-3) |
| 数学假设 | 给定时空输出和自然数 $i$。 |
| 数学结论 | $\psi_{i+1}=D\psi_i(1,F)+\alpha_{i+1}(\psi_i)$。 |
| Lean 声明 | [`SafeAutonomyCBF.hobfPsi_succ`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L69) |
| 适用限制 | Lean 中的 `α i` 对应原书 $\alpha_{i+1}$。用作时间导数时须有相应可微性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-005"></a>

### HOBF-005 · 时变交集的成员判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Membership in the HOBF intersection |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定义 3.2 与式 (3.3)–(3.5) · 覆盖 [式 (3.4)](Chapter3Coverage.md#eq-3-4) |
| 数学假设 | 指定时刻 $t$、状态 $z$ 和同一组增益。 |
| 数学结论 | $z\in C(t)$ 当且仅当所有 $0\le i<m$ 都满足 $\psi_i(z,t)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.mem_hobfIntersection_iff`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L73) |
| 适用限制 | 不把 $\psi_m$ 加入集合定义。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-006"></a>

### HOBF-006 · 由交集成员推出原始约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Original constraint from intersection membership |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定义 3.2 与式 (3.3)–(3.5) · 覆盖 [式 (3.4)](Chapter3Coverage.md#eq-3-4) |
| 数学假设 | $m>0$ 且 $z\in C(t)$。 |
| 数学结论 | $b(z,t)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.hobf_nonneg_of_mem`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L77) |
| 适用限制 | 逆向还须验证其余各层，见[注 3.1 的检验](../Tests/PublicAPI.lean#L75)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-007"></a>

### HOBF-007 · HOBF 增益在零点归零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Normalization of the HOBF gains |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定义 3.2 与式 (3.3)–(3.5) · 覆盖 [注 3.1](Chapter3Coverage.md#note-3-1) |
| 数学假设 | 已有 `IsHOBFWith` 证书，$i<m$。 |
| 数学结论 | $\alpha_{i+1}(0)=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.gain_zero`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L83) |
| 适用限制 | 对有限区间及非负半轴均成立，不推断负值上的符号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-008"></a>

### HOBF-008 · HOBF 各层沿解的链式法则

| 属性 | 内容 |
| --- | --- |
| 英文名称 | HOBF chain rule along a solution |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定义 3.2 与式 (3.3)–(3.5) · 覆盖 [式 (3.3)](Chapter3Coverage.md#eq-3-3) |
| 数学假设 | 已有 HOBF 证书、时间集 $T$ 上的解和 $t\in T$，$t\ge a$，$i<m$。 |
| 数学结论 | 沿解 $y_i(t)=\psi_i(x(t),t)$ 的域内导数可取 $y_{i+1}(t)-\alpha_{i+1}(y_i(t))$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.hasDerivWithinAt`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L89) |
| 适用限制 | 条件是给定解的域内导数关系，不涉及求解器或解的存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-009"></a>

### HOBF-009 · 有限区间上保持时变交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation on a finite solution segment |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定理 3.1 的项目条件版 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1) |
| 数学假设 | HOBF 证书从 $a$ 起有效，给定 $[t,u]$ 上的解，$a\le t$，初始成员条件在 $t$ 成立。实际遇到负值时相应增益非正，整段 $\psi_m\ge0$。 |
| 数学结论 | 每个 $s\in[t,u]$ 均有 $x(s)\in C(s)$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.mem_on`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L98) |
| 适用限制 | 最高阶条件在整段解上核实。无需预设这段解已在交集中。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-010"></a>

### HOBF-010 · 定理 3.1 的整段解充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Whole-trajectory sufficient condition for Theorem 3.1 |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定理 3.1 的项目条件版 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1) |
| 数学假设 | HOBF 证书，各增益对负值非正。从初始交集出发的每条半轴解均全程满足 $\psi_m\ge0$。 |
| 数学结论 | 时变交集前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.forwardInvariant_of_along`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L111) |
| 适用限制 | 整段假设超出式 (3.5)，见[反例三十四](Assumptions.md#hobf-exit)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-011"></a>

### HOBF-011 · 前向不变性与沿解最高阶条件等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equivalence with the top inequality along solutions |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定理 3.1 的项目条件版 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1) |
| 数学假设 | HOBF 证书和全部增益的负值非正延拓。 |
| 数学结论 | 交集前向不变当且仅当从初始交集出发的每条解全程满足 $\psi_m\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.forwardInvariant_iff_along`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L122) |
| 适用限制 | 必要方向直接用式 (3.5)。充分方向需要整段条件的独立证据，不能循环假设安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-012"></a>

### HOBF-012 · 沿解的交集成员时刻集闭性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed set of membership times along a solution |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定理 3.1 的辅助引理 |
| 数学假设 | 从 $a$ 起有效的 HOBF 证书和定义于该半轴的解。 |
| 数学结论 | 任意 $u$ 下，$[a,u]$ 内满足 $x(t)\in C(t)$ 的时刻集是闭集。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.isClosed_membership`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L132) |
| 适用限制 | 只需各受约束层的连续性，不要求最高阶表达式连续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-013"></a>

### HOBF-013 · 定理 3.1 的切触充要判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Tangency criterion for Theorem 3.1 |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定理 3.1 的项目条件版 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1) |
| 数学假设 | 有 HOBF 证书，$\alpha_1,\ldots,\alpha_{m-1}$ 在负值处非正。 |
| 数学结论 | 交集前向不变当且仅当从初始交集出发的每条解，在交集内每个 $\psi_{m-1}=\psi_m=0$ 的时刻起，$\psi_{m-1}$ 都能向右保持非负一段正时长。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.forwardInvariant_iff_tangency`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L170) |
| 适用限制 | 这是沿解的局部刻画。$m=1$ 无低层增益要求。仅在切触点验算零导数不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-014"></a>

### HOBF-014 · 末个约束取零时的严格充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict entry at the last active constraint |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定理 3.1 的项目条件版 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1) |
| 数学假设 | HOBF 证书与低层增益符号同 [HOBF-013](#hobf-013)。在交集内每当 $\psi_{m-1}=0$ 都有 $\psi_m>0$。 |
| 数学结论 | 时变交集前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.forwardInvariant_of_strict`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L211) |
| 适用限制 | 严格性只要求于指定零水平集，且并非必要，见[移动半直线](../Tests/HOBF.lean#L105)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-015"></a>

### HOBF-015 · 切触点的未来邻域充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward neighborhood condition at tangencies |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），定理 3.1 的项目条件版 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1) |
| 数学假设 | 有 HOBF 证书，各增益对负值非正。在交集内每个 $\psi_{m-1}=\psi_m=0$ 的点 $(t,z)$ 存在时空邻域，在其中所有时刻不早于 $t$ 的点都满足 $\psi_m\ge0$。 |
| 数学结论 | 时变交集前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.forwardInvariant_of_local`](../ILeanSafeAutonomyCBF/HOCBF/HOBF.lean#L223) |
| 适用限制 | 允许切触，但邻域检验须覆盖交集外的点。此充分条件不要求整个时空处处满足最高阶不等式。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-016"></a>

### HOBF-016 · 递推层只依赖先前增益

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Dependence on the gain prefix |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20–21 页，PDF 第 37–38 页），逐层选增益的项目推论 · 覆盖 [注 3.1](Chapter3Coverage.md#note-3-1) |
| 数学假设 | 向量场和输出相同。两组增益的前 $i$ 项逐项作为函数相等，即对每个 $0\le j<i$ 有 $\alpha_{j+1}=\beta_{j+1}$（Lean 中的 `α j = β j`）。 |
| 数学结论 | 两组递推所得的 $\psi_i$ 作为时空函数相等。 |
| Lean 声明 | [`SafeAutonomyCBF.hobfPsi_congr_of_lt`](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L28) |
| 适用限制 | 仅在指定点处增益值相等，未必保持下一次求导所需的函数一致性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-017"></a>

### HOBF-017 · 零值层的下一层恒等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursion at a zero level |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20–21 页，PDF 第 37–38 页），逐层选增益的项目推论 · 覆盖 [注 3.1](Chapter3Coverage.md#note-3-1) |
| 数学假设 | $\psi_i(p)=0$，且 $\alpha_{i+1}(0)=0$。从第 $i$ 层递推到下一层用原书的 $\alpha_{i+1}$，对应 Lean 中的 `α i`。 |
| 数学结论 | $\psi_{i+1}(p)=D_F\psi_i(p)$。 |
| Lean 声明 | [`SafeAutonomyCBF.hobfPsi_succ_of_eq_zero`](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L37) |
| 适用限制 | 把全导数解释为沿解导数还要有相应可微性和解方程。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-018"></a>

### HOBF-018 · 零值层负导数排除初始交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Negative derivative obstruction at a zero level |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20–21 页，PDF 第 37–38 页），逐层选增益的项目推论 · 覆盖 [注 3.1](Chapter3Coverage.md#note-3-1) |
| 数学假设 | $i+1<m$，$\psi_i(t,z)=0$，$\alpha_{i+1}(0)=0$ 且 $D_F\psi_i(t,z)<0$。原书的 $\alpha_{i+1}$ 对应 Lean 中的 `α i`。 |
| 数学结论 | $z$ 不属于时刻 $t$ 的非负交集。 |
| Lean 声明 | [`SafeAutonomyCBF.notMem_hobfIntersection_of_zero_of_neg`](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L43) |
| 适用限制 | 若 $i=m-1$，下一层不在初始条件中。此时检查的是式 (3.5)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-019"></a>

### HOBF-019 · 正值层的线性增益精确阈值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sharp linear gain threshold at a positive level |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20–21 页，PDF 第 37–38 页），逐层选增益的项目推论 · 覆盖 [注 3.1](Chapter3Coverage.md#note-3-1) |
| 数学假设 | $y>0$，导数 $d$ 与斜率 $k$ 为实数。 |
| 数学结论 | $k>\max(0,-d/y)$ 当且仅当 $k>0$ 且 $d+ky>0$。 |
| Lean 声明 | [`SafeAutonomyCBF.linearGain_pos_iff`](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L53) |
| 适用限制 | 严格不等式不含等号，不能在 $y=0$ 时使用该比值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-020"></a>

### HOBF-020 · 正斜率线性函数的 K 类性质

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Class K property of a positive linear gain |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20–21 页，PDF 第 37–38 页），逐层选增益的项目推论 · 覆盖 [注 3.1](Chapter3Coverage.md#note-3-1) |
| 数学假设 | 实斜率 $k>0$，任意实数集合 $D$。 |
| 数学结论 | $r\mapsto kr$ 满足 `ClassKOn` 在 $D$ 上的条件。 |
| Lean 声明 | [`SafeAutonomyCBF.classKOn_linearGain`](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L58) |
| 适用限制 | 只检查增益，不给出递推层可微性或最高阶符号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-021"></a>

### HOBF-021 · 指定初始点的逐层正增益构造

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise linear gains for strictly positive initial levels |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20–21 页，PDF 第 37–38 页），逐层选增益的项目推论 · 覆盖 [注 3.1](Chapter3Coverage.md#note-3-1) |
| 数学假设 | 给定 $p$ 和 $m$，$b(p)>0$。对任意正斜率序列，在 $i+1<m$ 时相应 $\psi_i$ 在 $p$ 可微。 |
| 数学结论 | 存在正斜率序列，保留所需可微性，且 $\psi_i(p)>0$ 对所有 $i<m$ 成立。 |
| Lean 声明 | [`SafeAutonomyCBF.exists_strict_initial_gains`](../ILeanSafeAutonomyCBF/HOCBF/InitialGains.lean#L66) |
| 适用限制 | 斜率可依赖 $p,m$。不产生完整 HOBF 证书，也不保证一组增益覆盖全部初值，见[反例 57](Assumptions.md#initial-gains-57)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-022"></a>

### HOBF-022 · 严格正交集包含于非负交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict intersection implies nonnegative membership |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），严格正初值的项目推论 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1) |
| 数学假设 | 同一向量场、输出、增益、阶数和时刻。 |
| 数学结论 | 所有 $i<m$ 均严格为正的状态属于式 (3.4) 的交集。 |
| Lean 声明 | [`SafeAutonomyCBF.hobfStrictIntersection_subset`](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L35) |
| 适用限制 | 拓扑内点未必逐层严格正，见[反例 34 的对照](../Tests/HOBFStrict.lean#L80)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-023"></a>

### HOBF-023 · 严格正初值的有限段保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict positivity along a solution segment |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），严格正初值的项目推论 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1) |
| 数学假设 | `IsHOBFWith` 证书，$a\le t$，解定义在 $[t,u]$ 上，初态各层 $\psi_i>0$（$i<m$）。 |
| 数学结论 | 整个闭区间上各受约束层严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.strict_on`](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L90) |
| 适用限制 | 不要求增益负侧符号。允许初值为零的情形仍需检查其他条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-024"></a>

### HOBF-024 · 指定斜率上界的逐层指数下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential lower bound with a supplied gain bound |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），严格正初值的项目推论 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1) |
| 数学假设 | 同 HOBF-023，$i<m$、$L>0$。按 Lean 的参数顺序记 $y_i(s)=\psi_i(s,x(s))$，对每个 $s\in[t,u]$ 要求 $\alpha_{i+1}(y_i(s))\le L y_i(s)$。原书的 $\alpha_{i+1}$ 对应 Lean 中的 `α i`。 |
| 数学结论 | 对 $s\in[t,u]$ 有 $y_i(s)\ge e^{-L(s-t)}y_i(t)$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.exp_lower_on`](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L126) |
| 适用限制 | 线性增益可用相应斜率。例如 $m=2$、$t\le u$，取 $\alpha_1(r)=r$、$\alpha_2(r)=2r$，则第 0 层可取 $L=1$，第 1 层须取 $L\ge2$。该估计不提供无限时域上一致的正裕度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-025"></a>

### HOBF-025 · 逐层正指数下界的存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of levelwise exponential lower bounds |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），严格正初值的项目推论 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1) |
| 数学假设 | 同 HOBF-023，并固定 $i<m$。 |
| 数学结论 | 存在 $L>0$ 使整个解段满足 HOBF-024 的指数下界。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.exists_exp_lower_on`](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L140) |
| 适用限制 | 由证书的 K 类 Lipschitz 条件提供，可随层而异，不主张最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hobf-026"></a>

### HOBF-026 · 严格正交集的时变前向不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance of the strict intersection |
| 来源 | [第 3.1 节](BookMap.md#step-8)（印刷第 20 页，PDF 第 37 页），严格正初值的项目推论 · 覆盖 [定理 3.1](Chapter3Coverage.md#thm-3-1)、[注 3.1](Chapter3Coverage.md#note-3-1) |
| 数学假设 | 给定从 $a$ 开始的 `IsHOBFWith` 证书。 |
| 数学结论 | `hobfStrictIntersection` 从 $a$ 起满足 `IsTimeVaryingInvariantFrom`。 |
| Lean 声明 | [`SafeAutonomyCBF.IsHOBFWith.strictInvariant`](../ILeanSafeAutonomyCBF/HOCBF/Strict.lean#L150) |
| 适用限制 | 结论量化已存在的射线解。既不证明解存在，也不自动覆盖非负交集的零值初态。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 3 章 · 时变相对阶与高阶控制障碍函数

下文记 $D_f=\partial_t+L_f$，$C(t)$ 为式 (3.4) 的交集。$P_m$ 表示按式 (3.6) 分开计算纯时间和空间导数的 `bookValue`，$R_m$ 表示按全导数递推的 `hocbfValue`。递推链指 `HasHOCBFChain`。印刷证书指 `IsBookHOCBFWith`，递推证书指 `IsHOCBFWith`，两者使用同一组增益。详见[假设与反例](Assumptions.md#hocbf)。

<a id="tdr-001"></a>

### TDR-001 · 时变输出的闭环全导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed-loop total derivative |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），时变相对阶的项目引理 |
| 数学假设 | 控制仿射系统，$b$ 在时空点 $p$ 可微，给定反馈 $k$。 |
| 数学结论 | 闭环全导数等于 $D_f b+L_g b\,k$，其中 $D_f=\partial_t+L_f$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.totalDerivative_closedLoop`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L53) |
| 适用限制 | 仅为点态恒等式，不要求也不推出反馈可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="tdr-002"></a>

### TDR-002 · 全漂移导数的零次迭代

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zeroth total drift iterate |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），时变相对阶的项目引理 |
| 数学假设 | 给定时变输出 $b$。 |
| 数学结论 | $D_f^0 b=b$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.iteratedTotalF_zero`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L61) |
| 适用限制 | 零阶不涉及求导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="tdr-003"></a>

### TDR-003 · 全漂移导数逐阶递推

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Successor total drift iterate |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），时变相对阶的项目引理 |
| 数学假设 | 给定非负阶数 $i$。 |
| 数学结论 | $D_f^{i+1} b=D_f(D_f^i b)$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.iteratedTotalF_succ`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L64) |
| 适用限制 | 用作经典导数时须验证被求导函数在该点可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="tdr-004"></a>

### TDR-004 · 自治输出的全漂移迭代

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Total drift iterates of a state output |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），时变相对阶的项目引理 |
| 数学假设 | 输出仅依赖状态，$b(t,z)=c(z)$。 |
| 数学结论 | 每阶 $D_f^i b$ 均等于 $L_f^i c$ 的时空提升。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.iteratedTotalF_autonomous`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L78) |
| 适用限制 | 等式遵循 Lean 的全函数导数约定，不能借此推断可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="tdr-005"></a>

### TDR-005 · 时变相对阶与定义 3.1 的衔接

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Autonomous specialization of time-dependent relative degree |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），时变相对阶的项目引理 · 覆盖 [注 3.2](Chapter3Coverage.md#note-3-2) |
| 数学假设 | $b(t,z)=c(z)$，时空区域为 $D$。 |
| 数学结论 | 在 $D$ 上的时变相对阶证书等价于在状态投影上的自治相对阶证书。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hasTimeRelativeDegreeOn_autonomous_iff`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L95) |
| 适用限制 | 投影无须来自直积区域。两种证书均要求区域非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="tdr-006"></a>

### TDR-006 · 时变相对阶向非空子区域限制

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction of time-dependent relative degree |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），时变相对阶的项目引理 |
| 数学假设 | 已有 $D$ 上的时变相对阶 $m$，非空 $D'\subseteq D$。 |
| 数学结论 | 在 $D'$ 上仍有相对阶 $m$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasTimeRelativeDegreeOn.mono`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L129) |
| 适用限制 | 不能据此扩大验证区域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="tdr-007"></a>

### TDR-007 · 相交时空区域上的阶数唯一性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of time-dependent relative degree |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），时变相对阶的项目引理 |
| 数学假设 | 两个时空区域各有同一系统与输出的统一阶数证书，并给定公共点。 |
| 数学结论 | 两个阶数相同。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasTimeRelativeDegreeOn.unique_of_mem`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L135) |
| 适用限制 | 公共点须同时匹配时间和状态。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="tdr-008"></a>

### TDR-008 · 沿解的低阶时变输出导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower time derivatives along a trajectory |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），时变相对阶的项目引理 |
| 数学假设 | 相对阶 $m$，解的时空图像全在证书区域内，时间集具有唯一微分，$i<m$。 |
| 数学结论 | 在该时间集上输出的第 $i$ 阶域内导数等于 $D_f^i b$ 沿解的值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasTimeRelativeDegreeOn.iteratedDerivWithin_eq`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L148) |
| 适用限制 | 需要整段解满足区域条件，单点证书不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="tdr-009"></a>

### TDR-009 · 相对阶处的实际输入项

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Leading time derivative with the actual input |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），时变相对阶的项目引理 |
| 数学假设 | 同 [TDR-008](#tdr-008) 的相对阶、解、区域和时间集假设，取集合中的一个时刻。 |
| 数学结论 | 第 $m$ 阶输出导数等于 $D_f^m b+L_gD_f^{m-1}b\,u$，取实际反馈值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasTimeRelativeDegreeOn.iteratedDerivWithin_leading`](../ILeanSafeAutonomyCBF/Dynamics/TimeVaryingRelativeDegree.lean#L168) |
| 适用限制 | 输入系数非零也可能在受限输入集上取常值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-001"></a>

### HOCBF-001 · 高阶控制递推的起点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Initial controlled barrier level |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 的递推版本 |
| 数学假设 | 给定 $b$ 与增益序列。 |
| 数学结论 | $\psi_0=b$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfPsi_zero`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L79) |
| 适用限制 | 增益从 Lean 下标 0 开始。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-002"></a>

### HOCBF-002 · 高阶控制递推的漂移步骤

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Drift step of the controlled barrier recursion |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 的递推版本 |
| 数学假设 | 给定第 $i$ 层。 |
| 数学结论 | $\psi_{i+1}=D_f\psi_i+\alpha_{i+1}(\psi_i)$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfPsi_succ`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L82) |
| 适用限制 | 这里只生成漂移部分，实际末级另加输入项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-003"></a>

### HOCBF-003 · 高阶安全交集的成员判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Membership in the high order safe intersection |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 的递推版本 |
| 数学假设 | 指定时刻、状态和阶数 $m$。 |
| 数学结论 | 属于 $C(t)$ 等价于每个 $i<m$ 均有 $\psi_i(t,z)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_hocbfRegion_iff`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L86) |
| 适用限制 | 不将末级控制不等式列为初值约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-004"></a>

### HOCBF-004 · 全导数递推的输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive control admissibility |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 的递推版本 · 覆盖 [式 (3.7)](Chapter3Coverage.md#eq-3-7) |
| 数学假设 | 指定时空点和控制 $u$。 |
| 数学结论 | 属于递推输入集等价于 $u\in U$ 且 $R_m\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_hocbfInputs_iff`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L90) |
| 适用限制 | 不对可行输入的存在性作保证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-005"></a>

### HOCBF-005 · 递推末级输入系数非零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonzero final input coefficient |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 的递推版本 |
| 数学假设 | 有递推链证书，时刻不早于 $a$。 |
| 数学结论 | $L_g\psi_{m-1}$ 在给定状态非零。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasHOCBFChain.last_ne_zero`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L94) |
| 适用限制 | 指环境输入空间上的线性映射，未考虑输入范围。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-006"></a>

### HOCBF-006 · 实际输入推出递推证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive certificate from admissible controls |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 的递推版本 |
| 数学假设 | 有递推链证书，每一时刻的交集内逐点存在递推允许输入。 |
| 数学结论 | 相同增益满足递推版上确界条件。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.isHOCBFWith_of_inputs`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L100) |
| 适用限制 | 逐点见证可以随时间和状态变化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-007"></a>

### HOCBF-007 · 紧输入集上的递推最大值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment of the recursive maximum |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 的递推版本 · 覆盖 [定义 3.3](Chapter3Coverage.md#def-3-3) |
| 数学假设 | 递推证书，输入集紧，$t\ge a$ 且 $z\in C(t)$。 |
| 数学结论 | 存在递推允许输入，在 $U$ 上最大化 $R_m$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsHOCBFWith.exists_isMaxOn`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L109) |
| 适用限制 | 没有推出跨状态连续选择。只要求闭性时见[反例三十八](Assumptions.md#hocbf-unattained)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-008"></a>

### HOCBF-008 · 低阶项不改变当前输入系数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Input row preserved by lower-order terms |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 的递推版本 |
| 数学假设 | 有时变相对阶 $m$，取区域内一点及 $i<m$。该时间切片上 $\psi_i$ 等于 $D_f^i b$ 加上前 $i$ 个迭代值的函数，后者在所取向量处可微。 |
| 数学结论 | 该点 $L_g\psi_i=L_gD_f^i b$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasTimeRelativeDegreeOn.row_of_lower_terms`](../ILeanSafeAutonomyCBF/HOCBF/Basic.lean#L124) |
| 适用限制 | 须给出低阶项表示。未假定任意增益递推都自动具备该表示。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-009"></a>

### HOCBF-009 · 印刷式的一阶展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order printed expansion |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），式 (3.6) 与全导数比较 |
| 数学假设 | 式 (3.6) 取 $m=1$。 |
| 数学结论 | $P_1=L_f b+L_g b\,u+\partial_t b+\alpha_1(b)$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.bookValue_one`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L44) |
| 适用限制 | 高阶余项为空，未假定输出自治。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-010"></a>

### HOCBF-010 · 印刷式的二阶展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Second-order printed expansion |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），式 (3.6) 与全导数比较 |
| 数学假设 | 式 (3.6) 取 $m=2$，分别计算时间与空间导数。 |
| 数学结论 | $P_2=L_f^2b+L_gL_f b\,u+\partial_t^2 b+L_f(\alpha_1\circ b)+\partial_t(\alpha_1\circ b)+\alpha_2(\psi_1)$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.bookValue_two`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L52) |
| 适用限制 | 这是指定读法的展开，不能直接与实际闭环末级等同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-011"></a>

### HOCBF-011 · 一阶时变表达式一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order agreement for time-dependent outputs |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），式 (3.6) 与全导数比较 · 覆盖 [式 (3.6)](Chapter3Coverage.md#eq-3-6) |
| 数学假设 | $b$ 在考察点可微。 |
| 数学结论 | 同一控制下 $R_1=P_1$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfValue_one_eq_bookValue`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L77) |
| 适用限制 | 未建立高阶一致性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-012"></a>

### HOCBF-012 · 二阶表达式的两个混合项

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Two mixed terms in the second-order discrepancy |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），式 (3.6) 与全导数比较 · 覆盖 [式 (3.6)](Chapter3Coverage.md#eq-3-6) |
| 数学假设 | $b$ 处处可微，$\partial_t b,L_f b,\alpha_1\circ b$ 在考察点可微，$L_g\psi_1=L_gL_f b$。 |
| 数学结论 | $R_2=P_2+\partial_t(L_f b)+L_f(\partial_t b)$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfValue_two_eq_bookValue_add_mixed`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L88) |
| 适用限制 | 无需交换微分次序。若两控制系数不同，还须单独比较输入项。见[反例三十七](Assumptions.md#hocbf-exit)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-013"></a>

### HOCBF-013 · 自治线性增益递推

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Linear gains in the autonomous recursion |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），注 3.3 和式 (3.9) · 覆盖 [式 (3.9)](Chapter3Coverage.md#eq-3-9)、[注 3.3](Chapter3Coverage.md#note-3-3) |
| 数学假设 | 取 $\alpha_{i+1}(r)=k_i r$。这里 $k_i$ 是从零编号的 Lean 系数，等于原书从一编号的第 $i+1$ 个斜率。 |
| 数学结论 | 下一漂移层为 $L_f\psi_i+k_i\psi_i$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.autonomousPsi_linear_succ`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L126) |
| 适用限制 | 代数恒等式不限制系数。K 类线性增益要求正斜率。此处只化简漂移递推。[交换增益测试](../Tests/LinearGainOrder.lean#L32)说明末行相同仍需核对初值域，见[一般 ECBF 等价的限制](Assumptions.md#ecbf-scope)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-014"></a>

### HOCBF-014 · 自治输出的递推层降维

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State-only reduction of recursive levels |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），注 3.2 和式 (3.8) |
| 数学假设 | $b(t,z)=c(z)$，增益仅依赖层值。 |
| 数学结论 | 任意阶的时空递推层等于对应状态递推层的提升。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfPsi_autonomous`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L133) |
| 适用限制 | 只比较漂移递推，不含实际输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-015"></a>

### HOCBF-015 · 印刷式退化为自治形式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reduction of the printed expression to the autonomous form |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），注 3.2 和式 (3.8) · 覆盖 [式 (3.8)](Chapter3Coverage.md#eq-3-8) |
| 数学假设 | 输出自治，$m>0$。 |
| 数学结论 | 所有正阶纯时间项消失，式 (3.6) 的被取上确界函数化为式 (3.8)。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.bookValue_autonomous`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L162) |
| 适用限制 | 比较表达式本身。逐项经典可微性须另查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-016"></a>

### HOCBF-016 · 自治递推的逐项求导展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Expansion of the autonomous drift recursion |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），注 3.2 和式 (3.8) |
| 数学假设 | $L_f^j c$ 对 $j<m$ 可微，各增益复合项的第 $j$ 次漂移迭代在 $i+j+1<m$ 时可微。 |
| 数学结论 | 第 $m$ 层等于 $L_f^m c$ 加各增益复合项的 $m-1-i$ 次漂移导数之和。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.autonomousPsi_expansion`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L179) |
| 适用限制 | $i$ 从 0 计到 $m-1$。尚未比较控制系数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-017"></a>

### HOCBF-017 · 任意正阶自治控制表达式一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Agreement of autonomous control expressions |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），注 3.2 和式 (3.8) · 覆盖 [式 (3.8)](Chapter3Coverage.md#eq-3-8)、[注 3.2](Chapter3Coverage.md#note-3-2) |
| 数学假设 | 自治输出，$m>0$，满足 [HOCBF-016](#hocbf-016) 的可微性及末层输入系数等于 $L_g L_f^{m-1}c$。 |
| 数学结论 | 对每个输入有 $R_m=P_m$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfValue_autonomous_eq_bookValue`](../ILeanSafeAutonomyCBF/HOCBF/Expansion.lean#L213) |
| 适用限制 | 一般时变输出不能直接套用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-018"></a>

### HOCBF-018 · 式 (3.7) 的输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Membership in the printed control set |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 和式 (3.6)–(3.7) · 覆盖 [式 (3.7)](Chapter3Coverage.md#eq-3-7) |
| 数学假设 | 指定时空点、增益和输入。 |
| 数学结论 | 属于印刷输入集等价于 $u\in U$ 且 $P_m\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_bookInputs_iff`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L63) |
| 适用限制 | 未引入全导数补偿。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-019"></a>

### HOCBF-019 · 逐点见证推出印刷式证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Printed certificate from admissible controls |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 和式 (3.6)–(3.7) |
| 数学假设 | 有递推链和纯导数证书，空间末行在 $b=0$ 时非零，每个交集点均有印刷允许输入。 |
| 数学结论 | 以相同增益获得印刷版定义 3.3 的证书。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.isBookHOCBFWith_of_inputs`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L67) |
| 适用限制 | 只建立上确界条件，见[定理 3.2 的反例](Assumptions.md#hocbf-exit)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-020"></a>

### HOCBF-020 · 紧输入集上的印刷式最大值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment of the printed maximum |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 和式 (3.6)–(3.7) · 覆盖 [定义 3.3](Chapter3Coverage.md#def-3-3) |
| 数学假设 | 有印刷证书，输入集紧，$t\ge a$ 且 $z\in C(t)$。 |
| 数学结论 | 存在式 (3.7) 的输入，在 $U$ 上最大化 $P_m$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsBookHOCBFWith.exists_isMaxOn`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L78) |
| 适用限制 | 逐点可选不保证所选控制器 Lipschitz 连续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-021"></a>

### HOCBF-021 · 相同约束值给出相同输入集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality of input sets from matching values |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 和式 (3.6)–(3.7) · 覆盖 [式 (3.7)](Chapter3Coverage.md#eq-3-7) |
| 数学假设 | 在给定时空点，对每个 $u\in U$ 有 $P_m=R_m$。 |
| 数学结论 | 两种允许输入集相等。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.bookInputs_eq_hocbfInputs_of_eq`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L92) |
| 适用限制 | 只需在 $U$ 上比较。未证明数值相等是必要条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-022"></a>

### HOCBF-022 · 从印刷式向递推式传递上确界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of the supremum by pointwise domination |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定义 3.3 和式 (3.6)–(3.7) |
| 数学假设 | 印刷证书，在 $t\ge a$ 的交集内，对所有 $u\in U$ 有 $P_m\le R_m$。 |
| 数学结论 | 递推版证书成立，保留原增益。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsBookHOCBFWith.toHOCBFWith_of_le`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L101) |
| 适用限制 | 交集内的比较不保证整条解上的控制选择满足约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-023"></a>

### HOCBF-023 · 一阶自治印刷式回到式 (2.13)

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order printed expression as a CBF value |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），与定义 2.3 的联系 · 覆盖 [式 (3.8)](Chapter3Coverage.md#eq-3-8) |
| 数学假设 | 自治输出 $c$，阶数为 1。 |
| 数学结论 | $P_1$ 与增益 $\alpha_1$ 的第 2 章 CBF 表达式相同。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.bookValue_one_autonomous`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L110) |
| 适用限制 | 仅为表达式的化简。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-024"></a>

### HOCBF-024 · 一阶自治递推输入集回到 CBF

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order recursive control set as a CBF control set |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），与定义 2.3 的联系 |
| 数学假设 | 自治输出 $c$，阶数为 1。 |
| 数学结论 | 递推输入集等于第 2 章相同输出及增益下的安全输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfInputs_one_autonomous`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L119) |
| 适用限制 | 不保证集合非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-025"></a>

### HOCBF-025 · 一阶自治递推证书推出定义 2.3

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order autonomous recursive certificate implies CBF |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），与定义 2.3 的联系 |
| 数学假设 | 自治输出具有一阶递推 HOCBF 证书。 |
| 数学结论 | 同一状态输出与首个增益构成定义 2.3 的 CBF 证书。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsHOCBFWith.toCBFWith`](../ILeanSafeAutonomyCBF/HOCBF/Book.lean#L131) |
| 适用限制 | 单向推论。第 2 章仅要求边界输入行非零，递推链的全域要求更强。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-026"></a>

### HOCBF-026 · 闭环解上的高阶递推导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed-loop derivative of a constrained level |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定理 3.2 的沿解引理 |
| 数学假设 | 递推链证书，给定闭环解及域内时刻 $t\ge a$，$i<m$。 |
| 数学结论 | 第 $i$ 层沿解的域内导数为 $\psi_{i+1}+L_g\psi_i\,u-\alpha_{i+1}(\psi_i)$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasHOCBFChain.hasDerivWithinAt`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L31) |
| 适用限制 | 使用实际反馈值，无须对反馈求导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-027"></a>

### HOCBF-027 · 末级之前的输入消去

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Cancellation before the last derivative |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定理 3.2 的沿解引理 |
| 数学假设 | 同 [HOCBF-026](#hocbf-026)，且 $i+1<m$。 |
| 数学结论 | 沿解导数为 $\psi_{i+1}-\alpha_{i+1}(\psi_i)$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasHOCBFChain.hasDerivWithinAt_lower`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L43) |
| 适用限制 | 依赖递推层的低阶输入行消失。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-028"></a>

### HOCBF-028 · 末级控制约束的导数解释

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative at the last constrained level |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定理 3.2 的沿解引理 |
| 数学假设 | 递推链证书，给定闭环解及域内时刻 $t\ge a$。 |
| 数学结论 | $\dot\psi_{m-1}=R_m-\alpha_m(\psi_{m-1})$，其中控制取实际值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasHOCBFChain.hasDerivWithinAt_last`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L51) |
| 适用限制 | 这里 $R_m$ 用全导数求得，一般不能换成 $P_m$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-029"></a>

### HOCBF-029 · 有限时间段上的高阶安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High order safety on a finite interval |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定理 3.2 的沿解引理 · 覆盖 [定理 3.2](Chapter3Coverage.md#thm-3-2) |
| 数学假设 | 递推链证书，$[t,d]$ 上有解，$t\ge a$ 且初态属于 $C(t)$。各层取负时对应增益非正，末约束层取负时 $R_m\ge0$。 |
| 数学结论 | 对每个 $s\in[t,d]$ 有 $x(s)\in C(s)$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasHOCBFChain.mem_on`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L63) |
| 适用限制 | 仅证明状态约束。控制属于 $U$ 应另行检查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-030"></a>

### HOCBF-030 · 定理 3.2 的全导数沿解版

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive invariance along safe-start solutions |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定理 3.2 的项目条件版 · 覆盖 [定理 3.2](Chapter3Coverage.md#thm-3-2) |
| 数学假设 | 递推链证书，增益在负半轴非正。每条从 $C(a)$ 出发的已有闭环解在所有 $s\ge a$ 上都取递推允许输入。 |
| 数学结论 | 时变交集 $C(t)$ 前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasHOCBFChain.forwardInvariant`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L95) |
| 适用限制 | 沿解的输入条件不能换成逐点上确界。结论不包含解的存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-031"></a>

### HOCBF-031 · 全域反馈的高阶安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance under a globally admissible feedback |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定理 3.2 的项目条件版 |
| 数学假设 | 递推链证书，各增益对负值非正，反馈在所有 $s\ge a$ 和所有状态上取递推允许输入。 |
| 数学结论 | 该反馈下 $C(t)$ 前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasHOCBFChain.forwardInvariant_of_feedback`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L105) |
| 适用限制 | 全域验证是较强的充分条件。可改用 [HOCBF-030](#hocbf-030)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-032"></a>

### HOCBF-032 · 交集内选取控制时的沿解充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Along-solution characterization for region-admissible feedback |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定理 3.2 的项目条件版 · 覆盖 [定理 3.2](Chapter3Coverage.md#thm-3-2) |
| 数学假设 | 递推链证书，增益负侧非正，反馈在每个 $C(s)$ 内取递推允许输入。 |
| 数学结论 | 交集不变等价于每条合格初值的已有解全程取递推允许输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasHOCBFChain.forwardInvariant_iff_along`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L114) |
| 适用限制 | 必要方向依赖交集内的反馈选择条件，不能据此断言任意安全控制都满足递推约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-033"></a>

### HOCBF-033 · 保留式 (3.7) 的比较充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance by comparison with the printed constraint |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定理 3.2 的项目条件版 · 覆盖 [定理 3.2](Chapter3Coverage.md#thm-3-2) |
| 数学假设 | 印刷证书，增益负侧非正。每条合格初值的已有解全程采用印刷允许输入，且对这些实际输入逐时有 $P_m\le R_m$。 |
| 数学结论 | 时变交集前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsBookHOCBFWith.forwardInvariant_of_le`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L124) |
| 适用限制 | 只在交集上比较不能直接套用。比较条件允许严格不等，不主张其为必要条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-034"></a>

### HOCBF-034 · 定理 3.2 的自治输出版本

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance for state outputs under the printed constraint |
| 来源 | [第 3.2 节](BookMap.md#step-8)（印刷第 21–22 页，PDF 第 38–39 页），定理 3.2 的项目条件版 · 覆盖 [定理 3.2](Chapter3Coverage.md#thm-3-2) |
| 数学假设 | 印刷证书、输出自治、增益负侧非正。每条合格初值的已有解全程采用印刷允许输入。 |
| 数学结论 | 任意正阶的交集前向不变。所需的逐项可微性与输入系数一致性由证书给出。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsBookHOCBFWith.forwardInvariant_autonomous`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L140) |
| 适用限制 | 不能删去自治假设后直接用于时变输出。见[双积分器正例](../Tests/HOCBFDoubleIntegrator.lean#L175)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-038"></a>

### HOCBF-038 · 全状态满足印刷式推出所有合格起点解全程满足

| 属性 | 内容 |
| --- | --- |
| 英文名称 | From global pointwise admissibility to admissibility on every safe-start solution |
| 来源 | [第 3 章](BookMap.md#step-8)式 (3.7) 和定理 3.2（印刷第 21–22 页，PDF 第 38–39 页）的项目补充 · 覆盖 [印刷式的全称条件](Chapter3Coverage.md#book-inputs-from) |
| 数学假设 | 同一反馈 $k$ 对每个 $s\ge a$ 及每个状态 $z$ 都满足 $k(s,z)\in U$ 且 $P_m(s,z,k(s,z))\ge0$。 |
| 数学结论 | 对每条从初始交集出发的已有闭环半轴解，沿解每个 $s\ge a$ 都满足式 (3.7)，包括离开交集后的时刻。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.satisfiesBookInputsFrom_of_forall`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L174) |
| 适用限制 | 只在交集内合格不足以使用该推论。结论不保证解存在或交集保持，见[反例五十](Assumptions.md#all-solutions-50)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-039"></a>

### HOCBF-039 · 由越界定位印刷行与递推行的符号分歧

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A sign mismatch along an exiting solution of the printed constraint |
| 来源 | [第 3 章](BookMap.md#step-8)式 (3.7) 和定理 3.2（印刷第 21–22 页，PDF 第 38–39 页）的项目补充 · 覆盖 [印刷式的全称条件](Chapter3Coverage.md#book-inputs-from) |
| 数学假设 | 具有 `IsBookHOCBFWith` 证书，各层增益对负值取非正值。固定反馈满足 `SatisfiesBookInputsFrom`。给定一条从初始交集出发的闭环半轴解及某个 $d\ge a$，且 $x(d)$ 在交集外。 |
| 数学结论 | 在同一条解上存在 $s\in[a,d]$，使 $\psi_{m-1}<0$ 且对该时刻实际输入有 $R_m<0\le P_m$。因而 [HOCBF-033](#hocbf-033) 的沿解比较前提在该处失效。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsBookHOCBFWith.exists_mismatch_of_exit`](../ILeanSafeAutonomyCBF/HOCBF/ForwardInvariance.lean#L181) |
| 适用限制 | $d$ 是已知越界的观测时刻，$s$ 无须是首次离开交集的时刻。单点符号分歧本身不足以反推越界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-040"></a>

### HOCBF-040 · 零阶交集等于全空间

| 属性 | 内容 |
| --- | --- |
| 英文名称 | The order-zero intersection is universal |
| 来源 | [第 3 章](BookMap.md#step-8)式 (3.3)–(3.4)、定理 3.2（印刷第 20、22 页）的输出推论与零阶边界 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | 任意输出、增益、时刻及控制仿射系统，递推阶数为零。 |
| 数学结论 | 零阶交集为全空间 $E$，因为没有自然数 $i<0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfRegion_zero`](../ILeanSafeAutonomyCBF/HOCBF/OutputSafety.lean#L29) |
| 适用限制 | 该恒等式不给出任何输出符号，见[反例五十二](Assumptions.md#zero-order-52)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-041"></a>

### HOCBF-041 · 从正阶交集提取输出非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Output nonnegativity at a positive-order member |
| 来源 | [第 3 章](BookMap.md#step-8)式 (3.3)–(3.4)、定理 3.2（印刷第 20、22 页）的输出推论与零阶边界 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | $0<m$，且 $z$ 属于时刻 $t$ 的前 $m$ 层交集。 |
| 数学结论 | $b(t,z)=\psi_0(t,z)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbf_nonneg_of_mem`](../ILeanSafeAutonomyCBF/HOCBF/OutputSafety.lean#L34) |
| 适用限制 | 这是对给定成员的结论，未证明交集保持。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-042"></a>

### HOCBF-042 · 从时间集上的交集保持提取输出安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Output safety on a given time set |
| 来源 | [第 3 章](BookMap.md#step-8)式 (3.3)–(3.4)、定理 3.2（印刷第 20、22 页）的输出推论与零阶边界 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | $0<m$。对每个 $t\in I$，$x(t)$ 属于对应时刻的前 $m$ 层交集。 |
| 数学结论 | 在同一个 $I$ 上逐时有 $b(t,x(t))\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbf_nonneg_on`](../ILeanSafeAutonomyCBF/HOCBF/OutputSafety.lean#L39) |
| 适用限制 | 适用于一般路径。采样执行还须确认 $I$ 上的读数来自实际保持段，见 [SD-026](#sd-026)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-043"></a>

### HOCBF-043 · 从时变不变性提取半轴解的输出安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Output safety along a solution from an invariant intersection |
| 来源 | [第 3 章](BookMap.md#step-8)式 (3.3)–(3.4)、定理 3.2（印刷第 20、22 页）的输出推论与零阶边界 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | $0<m$，前 $m$ 层交集从 $a$ 起对向量场 $F$ 不变。给定同一向量场的半轴解和完整初值。 |
| 数学结论 | 这条解上 $\forall t\ge a,\ b(t,x(t))\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.IsTimeVaryingInvariantFrom.hocbf_nonneg`](../ILeanSafeAutonomyCBF/HOCBF/OutputSafety.lean#L48) |
| 适用限制 | 不提供解的存在性。一般高阶情形下只检查 $b(a,x(a))\ge0$ 不足以替代全部初值。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 3 章 · ACC 的比较原理与输入可行性

本节收录由 [ACC 案例](Assumptions.md#acc)提炼的主库结果。车辆模型、原书参数、沿解推论和数值反例分别见[调用指南](LibraryUsage.md#acc)与[原书路线](BookMap.md#step-8)。[P2-08](Chapter3Remediation.md#p2-08-evidence)补充[速度正性与可行区间](Assumptions.md#acc-speed)，车辆专用声明保留在示例层。

<a id="fnd-014"></a>

### FND-014 · 有限非负区间上的二次 K 类增益

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic class K gain on a bounded interval |
| 来源 | [例 3.2 与第 3.3 节](BookMap.md#step-8)（印刷第 22–23 页，PDF 第 39–40 页），项目比较引理 |
| 数学假设 | $p>0$ 且 $d>0$。 |
| 数学结论 | $r\mapsto p r^2$ 在 $[0,d)$ 上满足定义 2.1，可取 Lipschitz 常数 $2pd$。 |
| Lean 声明 | [`SafeAutonomyCBF.isClassK_quadratic`](../ILeanSafeAutonomyCBF/Foundations/QuadraticComparison.lean#L27) |
| 适用限制 | 具体应用时，需另外验证该区间覆盖将使用的非负值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-015"></a>

### FND-015 · 二次增益在非负半轴上无统一 Lipschitz 界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | No global Lipschitz constant for the quadratic gain |
| 来源 | [例 3.2 与第 3.3 节](BookMap.md#step-8)（印刷第 22–23 页，PDF 第 39–40 页），项目比较引理 |
| 数学假设 | $p>0$。 |
| 数学结论 | 不存在使 $r\mapsto p r^2$ 在 $[0,\infty)$ 上满足 Lipschitz 条件的有限常数。 |
| Lean 声明 | [`SafeAutonomyCBF.quadratic_not_lipschitzOn_ray`](../ILeanSafeAutonomyCBF/Foundations/QuadraticComparison.lean#L38) |
| 适用限制 | 不排除局部 Lipschitz 性或 [FND-014](#fnd-014) 的有限范围结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-016"></a>

### FND-016 · 二次增益在负值侧的符号

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict positivity of the quadratic gain at negative arguments |
| 来源 | [例 3.2 与第 3.3 节](BookMap.md#step-8)（印刷第 22–23 页，PDF 第 39–40 页），项目比较引理 |
| 数学假设 | $p>0$ 且 $r<0$。 |
| 数学结论 | $p r^2>0$，不满足 [HOCBF-030](#hocbf-030) 中的负值侧符号条件。 |
| Lean 声明 | [`SafeAutonomyCBF.quadratic_pos_of_neg`](../ILeanSafeAutonomyCBF/Foundations/QuadraticComparison.lean#L50) |
| 适用限制 | 此处沿用平方多项式在全实轴上的取值，不涉及其他延拓。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="fnd-017"></a>

### FND-017 · 二次微分不等式的保号引理

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegativity under a quadratic differential inequality |
| 来源 | [例 3.2 与第 3.3 节](BookMap.md#step-8)（印刷第 22–23 页，PDF 第 39–40 页），项目比较引理 · 覆盖 [例 3.2](Chapter3Coverage.md#ex-3-2) |
| 数学假设 | 闭区间 $[a,d]$ 上 $y$ 具有域内导数 $v$，$y(a)\ge0$ 且全段 $v+p y^2\ge0$，$p$ 为实常数。 |
| 数学结论 | 全段 $y\ge0$。在该段为 $py$ 取常数下界 $c$，对 $e^{ct}y$ 应用负值处的导数判据。 |
| Lean 声明 | [`SafeAutonomyCBF.nonneg_of_quadratic_deriv`](../ILeanSafeAutonomyCBF/Foundations/QuadraticComparison.lean#L58) |
| 适用限制 | 无需 $p>0$ 或负值增益保号，但要求给定区间上确有这样的函数及导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-016"></a>

### CON-016 · 有界标量控制与一族上界的联合可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint feasibility of scalar upper bounds on an interval |
| 来源 | [例 3.2 与第 3.3 节](BookMap.md#step-8)（印刷第 22–23 页，PDF 第 39–40 页），项目可行性引理 · 覆盖 [ACC 输入](Chapter3Coverage.md#acc-inputs) |
| 数学假设 | 输入区间为 $[\ell,h]$，各行要求 $u\le B_i$。 |
| 数学结论 | 共同输入存在当且仅当 $\ell\le h$ 且对每个 $i$ 都有 $\ell\le B_i$。可取 $u=\ell$。 |
| Lean 声明 | [`SafeAutonomyCBF.isJointlyFeasible_Icc_upper_iff`](../ILeanSafeAutonomyCBF/Constraints/ScalarBounds.lean#L25) |
| 适用限制 | 覆盖空族及反向区间。结论针对同一时刻的一组上界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-017"></a>

### CON-017 · 单条控制上界与输入区间的交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact intersection of one upper bound and an input interval |
| 来源 | [例 3.2 与第 3.3 节](BookMap.md#step-8)（印刷第 22–23 页，PDF 第 39–40 页），项目可行性引理 · 覆盖 [ACC 输入](Chapter3Coverage.md#acc-inputs) |
| 数学假设 | 约束函数对每个标量 $u$ 均满足 $F(u)=B-u$。 |
| 数学结论 | 在 $[\ell,h]$ 上满足 $F(u)\ge0$ 的集合恰为 $[\ell,\min(h,B)]$。 |
| Lean 声明 | [`SafeAutonomyCBF.inputs_sub_nonneg_Icc`](../ILeanSafeAutonomyCBF/Constraints/ScalarBounds.lean#L36) |
| 适用限制 | 端点相等时为单点，左端点较大时为空。见 [ACC 区间判据](Assumptions.md#acc-feasibility)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-018"></a>

### CON-018 · 递减仿射控制约束的精确上确界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact extended-real supremum of a decreasing affine row |
| 来源 | [例 3.2 与第 3.3 节](BookMap.md#step-8)（印刷第 22–23 页，PDF 第 39–40 页），项目可行性引理 · 覆盖 [ACC 输入](Chapter3Coverage.md#acc-inputs) |
| 数学假设 | $\ell\le h$，对所有 $u$ 有 $F(u)=B-u$。 |
| 数学结论 | 在 $[\ell,h]$ 上，$F$ 的扩展实数上确界为 $B-\ell$，在下端点取到。 |
| Lean 声明 | [`SafeAutonomyCBF.iSup_sub_input_Icc`](../ILeanSafeAutonomyCBF/Constraints/ScalarBounds.lean#L43) |
| 适用限制 | 非空区间是前提。若值严格为负，不存在允许输入，见[反例三十九](Assumptions.md#acc-linear-exit)和[反例四十](Assumptions.md#acc-quadratic-exit)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-035"></a>

### HOCBF-035 · 按层使用标量比较的高阶沿解安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High order safety from levelwise comparison along a solution |
| 来源 | [例 3.2 与第 3.3 节](BookMap.md#step-8)（印刷第 22–23 页，PDF 第 39–40 页），项目沿解安全性定理 |
| 数学假设 | 给定闭区间 $[a,d]$ 上的闭环解和交集初值。对每个 $i<m$ 和 $t\in[a,d]$，时空函数 $\psi_i$ 在 $(t,x(t))$ 处可微（`DifferentiableAt`）。当 $i+1<m$ 时，该层输入系数沿解为零。每层满足标量保号原理，实际输入全段属于递推输入集。 |
| 数学结论 | 在整段解上维持所有受约束层的非负性。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbf_mem_on_of_comparison`](../ILeanSafeAutonomyCBF/HOCBF/AlongSolution.lean#L31) |
| 适用限制 | 仅验证复合函数 $t\mapsto\psi_i(t,x(t))$ 的一元可微性不够。无需全状态证书，不从该结论推断区域内其他状态存在允许输入。标量原理须独立证明。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-036"></a>

### HOCBF-036 · 增益保号条件下的区间安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Segment safety for gains nonpositive on negative inputs |
| 来源 | [例 3.2 与第 3.3 节](BookMap.md#step-8)（印刷第 22–23 页，PDF 第 39–40 页），项目沿解安全性定理 |
| 数学假设 | 解、初值、输入系数和实际选择同 [HOCBF-035](#hocbf-035)。对每个 $i<m$ 和 $t\in[a,d]$，时空函数 $\psi_i$ 在 $(t,x(t))$ 处可微（`DifferentiableAt`）。各层增益对任何负值非正。 |
| 数学结论 | 约束交集在给定解的整个闭区间上保持。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbf_mem_on_of_sign`](../ILeanSafeAutonomyCBF/HOCBF/AlongSolution.lean#L72) |
| 适用限制 | 此符号条件适用于正线性增益，不能直接用于全实轴上的正系数平方函数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hocbf-037"></a>

### HOCBF-037 · 任意阶二次增益的沿解安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High order segment safety with literal quadratic gains |
| 来源 | [例 3.2 与第 3.3 节](BookMap.md#step-8)（印刷第 22–23 页，PDF 第 39–40 页），项目沿解安全性定理 · 覆盖 [例 3.2](Chapter3Coverage.md#ex-3-2) |
| 数学假设 | 解、初值、输入系数和实际选择同 [HOCBF-035](#hocbf-035)。对每个 $i<m$ 和 $t\in[a,d]$，时空函数 $\psi_i$ 在 $(t,x(t))$ 处可微（`DifferentiableAt`）。各层增益为 $\alpha_{i+1}(r)=p_i r^2$，系数可以不同。 |
| 数学结论 | 由 [FND-017](#fnd-017) 自末约束层向下递推，所有约束层在整段保持非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbf_mem_on_quadratic`](../ILeanSafeAutonomyCBF/HOCBF/AlongSolution.lean#L87) |
| 适用限制 | 仅为沿解结论，既不要求也不推出全交集的上确界条件。作为 K 类使用时还须核对正系数和取值范围。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 3.4 节 · 多输入与积分型高阶控制障碍函数

<a id="dyn-008"></a>

### DYN-008 · 增广解与两条分量方程等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint dynamics and the two component equations |
| 来源 | [式 (3.15)–(3.18)](BookMap.md#step-8)（印刷第 25–26 页，PDF 第 42–43 页）的项目推论 · 覆盖 [式 (3.15)](Chapter3Coverage.md#eq-3-15) |
| 数学假设 | 给定原系统、辅助系统、重构映射 $R,J$、同一反馈 $k$ 和曲线 $y=(x,z)$。 |
| 数学结论 | 在时间集 $T$ 上，$y$ 是增广解当且仅当 $x$ 在 $u=R u_n+Jz$ 下满足原方程，且 $z$ 在 $\nu$ 下满足辅助方程，$(u_n,\nu)=k(t,y(t))$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.solutionOn_augment_iff`](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L95) |
| 适用限制 | 反向要求两个分量使用同一组兼容的曲线和输入，未由原初值构造辅助解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-009"></a>

### DYN-009 · 增广解投影到原系统

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection to the original dynamics |
| 来源 | [式 (3.15)–(3.18)](BookMap.md#step-8)（印刷第 25–26 页，PDF 第 42–43 页）的项目推论 |
| 数学假设 | $y=(x,z)$ 是反馈 $k$ 下的增广解，时间集为 $T$。 |
| 数学结论 | $x$ 在重构控制 $R u_n+Jz$ 下满足式 (2.11)，其中 $u_n$ 取自 $k(t,y(t))$ 的直接输入分量。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.solutionOn_augment_fst`](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L107) |
| 适用限制 | 结论针对所给增广解，原始输入可行性另见 [DYN-011](#dyn-011)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-010"></a>

### DYN-010 · 增广解投影到辅助系统

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection to the auxiliary dynamics |
| 来源 | [式 (3.15)–(3.18)](BookMap.md#step-8)（印刷第 25–26 页，PDF 第 42–43 页）的项目推论 |
| 数学假设 | $y=(x,z)$ 是反馈 $k$ 下的增广解，时间集为 $T$。 |
| 数学结论 | $z$ 在辅助控制 $\nu$ 下满足式 (3.15)，其中 $\nu$ 取自 $k(t,y(t))$ 的辅助输入分量。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.solutionOn_augment_snd`](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L112) |
| 适用限制 | 辅助方程本身不保证 $z$ 的指定分量始终在原输入界内。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-011"></a>

### DYN-011 · 重构输入满足原系统约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Admissibility of the reconstructed input |
| 来源 | [式 (3.15)–(3.18)](BookMap.md#step-8)（印刷第 25–26 页，PDF 第 42–43 页）的项目推论 |
| 数学假设 | 直接输入 $u_n\in U_n$，辅助状态 $z\in D$，且对任意 $n\in U_n,w\in D$ 都有 $Rn+Jw\in U$。 |
| 数学结论 | 在所考察时刻，沿 $y$ 重构的输入 $R u_n+Jz$ 属于原系统输入集 $U$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.liftedInput_mem`](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L119) |
| 适用限制 | 这是逐点判据。沿解使用须另证直接输入和辅助状态的约束全程成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-012"></a>

### DYN-012 · 非仿射增广解与分量解等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Solution equivalence for non-affine augmentation |
| 来源 | [注 3.4、式 (3.21)](BookMap.md#step-8)（印刷第 28 页，PDF 第 45 页）的项目推论 · 覆盖 [式 (3.21)](Chapter3Coverage.md#eq-3-21)、[注 3.4](Chapter3Coverage.md#note-3-4) |
| 数学假设 | 原方程为 $\dot x=F(x,u)$，$F$ 局部 Lipschitz，给定辅助控制仿射系统、反馈和成对曲线 $(x,u)$。 |
| 数学结论 | 这对曲线满足式 (3.21) 当且仅当 $x$ 以 $u$ 为输入满足原方程，且 $u$ 按同一反馈满足辅助方程。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.solutionOn_augmentNonAffine_iff`](../ILeanSafeAutonomyCBF/Dynamics/Augmentation.lean#L141) |
| 适用限制 | 允许 $F$ 对原输入非线性。未推出控制约束成立或增广系统具有 iHOCBF。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-013"></a>

### RD-013 · 非空子区域的通道阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Channel degree on a nonempty subregion |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 |
| 数学假设 | 输出 $b$ 沿通道 $e$ 在 $D$ 上的阶为 $m$，$\varnothing\ne D'\subseteq D$。 |
| 数学结论 | $b$ 沿 $e$ 在 $D'$ 上的阶也为 $m$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasChannelDegreeOn.mono`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L55) |
| 适用限制 | 只可缩小区域。单点阶数不保证在整个邻域一致。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-014"></a>

### RD-014 · 通道首次非零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First nonzero coefficient of an input channel |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 |
| 数学假设 | 通道 $e$ 在 $D$ 上的阶为 $m$，$z\in D$，$i<m$。 |
| 数学结论 | $L_gL_f^i b(z)e\ne 0$ 当且仅当 $i+1=m$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasChannelDegreeOn.input_ne_zero_iff`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L61) |
| 适用限制 | 这是漂移迭代的通道系数。其他通道更早出现时仍需保留其贡献。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-015"></a>

### RD-015 · 改变单通道设置对仿射行的影响

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Effect of varying one channel in an affine row |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 |
| 数学假设 | 通道 $e$ 的阶为 $m$，$z\in D$，$i<m$，固定输入 $u$ 与两个不同标量 $a,c$。 |
| 数学结论 | 将 $u+ae$ 与 $u+ce$ 代入第 $i+1$ 个仿射行，所得值不同当且仅当 $i+1=m$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasChannelDegreeOn.perturb_iff`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L72) |
| 适用限制 | 两个输入取自环境空间，未必同时满足输入约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-016"></a>

### RD-016 · 相交区域通道阶一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Agreement of channel degrees on intersecting regions |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 |
| 数学假设 | 同一输出沿同一通道在 $D,D'$ 上的阶分别为 $m,n$，给定 $z\in D\cap D'$。 |
| 数学结论 | $m=n$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasChannelDegreeOn.unique_of_mem`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L85) |
| 适用限制 | 两区域的共同点须满足两份证书的非退化条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-017"></a>

### RD-017 · 固定区域通道阶唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of channel degree |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 |
| 数学假设 | 同一输出沿同一通道在 $D$ 上同时具有阶 $m,n$。 |
| 数学结论 | $m=n$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasChannelDegreeOn.unique`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L96) |
| 适用限制 | 不保证该通道存在有限阶，见[缺失通道测试](../Tests/ChannelDegree.lean#L116)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-018"></a>

### RD-018 · 独立激活通道时的低阶沿解公式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower derivatives for an isolated channel |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 |
| 数学假设 | 通道 $e$ 的阶为 $m$，输入为 $k(t,x)e$，给定闭环解 $x$，$x(T)\subseteq D$，$T$ 满足 $\mathrm{UniqueDiffOn}$，$i<m$。 |
| 数学结论 | $b\circ x$ 在 $T$ 上的第 $i$ 阶域内导数等于 $L_f^i b\circ x$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasChannelDegreeOn.iteratedDerivWithin_eq`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L105) |
| 适用限制 | 整段输入须沿指定方向。对多个同时激活的方向不可直接套用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-019"></a>

### RD-019 · 独立通道的首个含输入导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Leading derivative for an isolated channel |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 |
| 数学假设 | 通道 $e$ 的阶为 $m$，输入为 $k(t,x)e$，闭环解满足 $x(T)\subseteq D$，$T$ 满足 $\mathrm{UniqueDiffOn}$ 且 $t\in T$。 |
| 数学结论 | $b\circ x$ 在 $t$ 沿 $T$ 的第 $m$ 阶导数为 $L_f^m b(x(t))+(L_gL_f^{m-1}b(x(t))e)k(t,x(t))$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasChannelDegreeOn.iteratedDerivWithin_leading`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L123) |
| 适用限制 | 其他通道可产生额外时间导数，见[双输入测试](../Tests/ChannelDegree.lean#L151)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-020"></a>

### RD-020 · 整行相对阶不超过任一通道阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full row degree is at most each channel degree |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 |
| 数学假设 | 在同一非空区域 $D$ 上，整行相对阶为 $m$，方向 $e$ 的通道阶为 $n$。 |
| 数学结论 | $m\le n$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.le_channel_degree`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L140) |
| 适用限制 | 只给一个通道时不保证等号成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-021"></a>

### RD-021 · 分通道阶数向量唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of the indexed degree family |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 |
| 数学假设 | 输出、区域和方向族 $j\mapsto e_j$ 相同，两组阶数均满足定义 3.4。 |
| 数学结论 | 两组阶数作为函数相等，逐个通道对应。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeSetOn.unique`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L150) |
| 适用限制 | 保留相同阶数的不同通道。重新排序方向时也要相应重排阶数。空族只得到[两个空函数相等](../Tests/ChannelFamily.lean#L25)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-022"></a>

### RD-022 · 张成时整行相对阶恰为最小通道阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full row degree and the least channel degree |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 · 覆盖 [定义 3.4](Chapter3Coverage.md#def-3-4) |
| 数学假设 | 各方向 $e_j$ 的阶为 $m_j$，且方向族张成整个输入空间。 |
| 数学结论 | 定义 3.1 的相对阶为 $m$ 当且仅当 $m$ 是 $\{m_j\}$ 的最小元。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeSetOn.hasRelativeDegreeOn_iff_isLeast`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L165) |
| 适用限制 | 不能对任意选取的通道子族直接取最小值，见[子族测试](../Tests/ChannelDegree.lean#L90)。空族只在平凡输入空间中张成，此时[等价式两侧均为假](../Tests/ChannelFamily.lean#L44)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-023"></a>

### RD-023 · 有限非空张成族取到最小与最大阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Extrema of a finite spanning family |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 · 覆盖 [定义 3.4](Chapter3Coverage.md#def-3-4) |
| 数学假设 | 通道指标有限非空，方向族张成输入空间，每一通道都有统一的有限阶。 |
| 数学结论 | 存在指标 $l,r$，使整行相对阶为 $m_l$，且 $m_l,m_r$ 分别是所有通道阶的最小元和最大元。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeSetOn.extrema`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L190) |
| 适用限制 | 最大阶给出增广目标，仍需检验实际增广系统的阶数。空族即使有限，也没有可供取极值的指标。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-024"></a>

### RD-024 · 辅助积分链阶数差及其范围

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integrator depth from channel degree gaps |
| 来源 | [定义 3.4 与式 (3.15)](BookMap.md#step-8)（印刷第 24–25 页，PDF 第 41–42 页）的项目推论 · 覆盖 [式 (3.15)](Chapter3Coverage.md#eq-3-15) |
| 数学假设 | 各通道阶为 $m_j$，$M$ 是它们的最大元，给定指标 $j$。 |
| 数学结论 | 取 $d_j=M-m_j$，则 $m_j+d_j=M$，$d_j<M$，且 $d_j>0$ 当且仅当 $m_j<M$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeSetOn.auxiliary_depth`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L207) |
| 适用限制 | 这是阶数之间的算术关系。它不保证辅助系统存在或原始输入界得以保持。已取到的最大元包含通道见证，仅有上界不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-025"></a>

### RD-025 · 空方向族的全称条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vacuous channel condition for an empty index type |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 · 覆盖 [定义 3.4](Chapter3Coverage.md#def-3-4) |
| 数学假设 | 方向指标类型 $\iota$ 为空，区域 $D$、方向函数和阶数函数任意。 |
| 数学结论 | `HasRelativeDegreeSetOn` 成立，包括 $D=\varnothing$ 的情形。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeSetOn.of_isEmpty`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L216) |
| 适用限制 | 只能逐指标取证。空族不提供实际通道、区域非空性或极值，见[空族测试](../Tests/ChannelFamily.lean#L29)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-026"></a>

### RD-026 · 非空方向族证书推出区域非空

| 属性 | 内容 |
| --- | --- |
| 英文名称 | An inhabited channel family certifies a nonempty region |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 · 覆盖 [定义 3.4](Chapter3Coverage.md#def-3-4) |
| 数学假设 | 已知 `HasRelativeDegreeSetOn`，并有 `Nonempty ι`。 |
| 数学结论 | 区域 $D$ 非空。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeSetOn.region_nonempty`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L220) |
| 适用限制 | 不要求有限或张成。空指标类型无法提供所需的通道见证，见[空区域等价式](../Tests/ChannelFamily.lean#L63)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rd-027"></a>

### RD-027 · 通道阶数值域中的每一阶均为正

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positivity of an attained channel order |
| 来源 | [定义 3.4](BookMap.md#step-8)（印刷第 24 页，PDF 第 41 页）的项目推论 · 覆盖 [定义 3.4](Chapter3Coverage.md#def-3-4) |
| 数学假设 | 已知 `HasRelativeDegreeSetOn` 且 $m\in\mathrm{range}(r)$，其中 $r$ 为阶数函数。 |
| 数学结论 | $0<m$。特别地，取 $m=r(j)$ 得到指定通道的正阶结论。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeSetOn.order_pos`](../ILeanSafeAutonomyCBF/Dynamics/ChannelDegree.lean#L227) |
| 适用限制 | 值域成员关系自带指标见证。该结论本身不产生极值，也不要求方向族张成。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-001"></a>

### IHOCBF-001 · 辅助交集蕴含输入界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Auxiliary intersection implies input bounds |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.17)–(3.18)（印刷第 26 页，PDF 第 43 页） · 覆盖 [式 (3.17)](Chapter3Coverage.md#eq-3-17) |
| 数学假设 | 各通道阶数均为正，辅助状态属于双侧初始交集。 |
| 数学结论 | 所有被积分的原输入落在各自闭区间中。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.region_subset_box`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L65) |
| 适用限制 | 反向包含对高阶通道可能失效。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-002"></a>

### IHOCBF-002 · 一阶通道的辅助交集等于输入盒

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order auxiliary region equals the box |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.17)–(3.18)（印刷第 26 页，PDF 第 43 页） · 覆盖 [式 (3.17)](Chapter3Coverage.md#eq-3-17) |
| 数学假设 | 每个辅助通道的阶数均为一。 |
| 数学结论 | 任意时刻的双侧交集恰是各原始输入上下界的原像。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.region_eq_box_of_one`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L71) |
| 适用限制 | 只化简初始状态约束，仍需检验实际辅助控制。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-003"></a>

### IHOCBF-003 · 沿辅助解保持全部边界约束层

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of both auxiliary chains |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.17)–(3.18)（印刷第 26 页，PDF 第 43 页） · 覆盖 [式 (3.18)](Chapter3Coverage.md#eq-3-18) |
| 数学假设 | 辅助链有效，增益在负值侧非正。给定半轴解满足全层初值，同一控制始终满足两侧末级条件。 |
| 数学结论 | 每个通道上下两条链的所有受约束层始终非负。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.HasChains.stays`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L82) |
| 适用限制 | 若只初始化原输入，见[反例四十二](Assumptions.md#ihocbf-box)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-004"></a>

### IHOCBF-004 · 积分输入保持原始上下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of original actuator limits |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.17)–(3.18)（印刷第 26 页，PDF 第 43 页） · 覆盖 [式 (3.18)](Chapter3Coverage.md#eq-3-18) |
| 数学假设 | 同 [IHOCBF-003](#ihocbf-003)，对固定辅助解验证式 (3.18)。 |
| 数学结论 | 所有时刻满足式 (3.17)。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.HasChains.bounds`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBounds.lean#L92) |
| 适用限制 | 给出闭区间界，不保证严格内点或全部辅助坐标有界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-005"></a>

### IHOCBF-005 · 联合输入通过增广主约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint input implies augmented admissibility |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5 及式 (3.16)–(3.19)（印刷第 26–27 页，PDF 第 43–44 页） |
| 数学假设 | 新决策同时属于直达输入集与辅助允许集，并满足全导数末级行。 |
| 数学结论 | 该决策属于增广系统的普通 HOCBF 允许输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.inputs_subset`](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L78) |
| 适用限制 | 普通允许集未必满足状态依赖的辅助约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-006"></a>

### IHOCBF-006 · 增广末级行按两组控制分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine split of the augmented terminal row |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5 及式 (3.16)–(3.19)（印刷第 26–27 页，PDF 第 43–44 页） · 覆盖 [式 (3.16)](Chapter3Coverage.md#eq-3-16) |
| 数学假设 | 给定增广系统、输出、递推数据、当前点与两组决策。 |
| 数学结论 | 末级值为漂移递推值、直达输入项和辅助控制项之和。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.value_split`](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L84) |
| 适用限制 | 固定增广状态后的代数分解，求漂移导数时仍须保留积分输入的变化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-007"></a>

### IHOCBF-007 · 由实际选择构造积分障碍证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integral certificate from pointwise witnesses |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5 及式 (3.16)–(3.19)（印刷第 26–27 页，PDF 第 43–44 页） · 覆盖 [式 (3.19)](Chapter3Coverage.md#eq-3-19) |
| 数学假设 | 主链与两侧辅助链满足相对阶和正则性条件，辅助阶较小，主交集上每点都有联合可行决策。 |
| 数学结论 | 得到指定增广系统与增益的定义 3.5 证书。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.isIHOCBFWith_of_inputs`](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L94) |
| 适用限制 | 逐点存在性不保证可微反馈或闭环解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-008"></a>

### IHOCBF-008 · 紧决策域上的联合最大值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment on a compact joint decision domain |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5 及式 (3.16)–(3.19)（印刷第 26–27 页，PDF 第 43–44 页） · 覆盖 [式 (3.19)](Chapter3Coverage.md#eq-3-19) · [库内调用](../Examples/CompactIntegral.lean#L163)与[下游调用](../integration/Downstream/IntegralDemo/Model.lean#L228) |
| 数学假设 | 定义 3.5 的固定证书，时刻在起点之后或等于起点，状态属于主交集，当前决策域紧。 |
| 数学结论 | 存在联合可行决策且在该域取得最大值。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.IsIHOCBFWith.exists_isMaxOn`](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L105) |
| 适用限制 | 紧性作用于当前直达和辅助决策的乘积，只证明单点选择。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-009"></a>

### IHOCBF-009 · 积分证书推出增广 HOCBF 证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integral certificate implies augmented HOCBF |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5 及式 (3.16)–(3.19)（印刷第 26–27 页，PDF 第 43–44 页） |
| 数学假设 | 给定式 (3.19) 在状态依赖决策域上的固定证书。 |
| 数学结论 | 改用增广系统的固定输入域后，主链仍具有定义 3.3 的递推证书。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.IsIHOCBFWith.toHOCBFWith`](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L121) |
| 适用限制 | 扩大输入域只能沿这一方向推理，不能丢弃辅助输入界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-010"></a>

### IHOCBF-010 · 增广主交集前向不变

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance of the main augmented intersection |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定理 3.3（印刷第 27 页，PDF 第 44 页）的条件版 · 覆盖 [定理 3.3](Chapter3Coverage.md#thm-3-3) |
| 数学假设 | 固定 iHOCBF 证书，主增益负侧非正。每条主交集出发的给定半轴解全程满足实际联合约束。 |
| 数学结论 | 增广主交集对给定控制器前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.IsIHOCBFWith.forwardInvariant`](../ILeanSafeAutonomyCBF/HOCBF/IntegralSafety.lean#L43) |
| 适用限制 | 不单独保证辅助状态已正确初始化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-011"></a>

### IHOCBF-011 · 给定增广解的联合安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint safety along an augmented solution |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定理 3.3（印刷第 27 页，PDF 第 44 页）的条件版 · 覆盖 [定理 3.3](Chapter3Coverage.md#thm-3-3) |
| 数学假设 | 给定 iHOCBF 证书、两类增益保号、联合全层初值和半轴解，实际控制沿该解满足联合约束。 |
| 数学结论 | 主交集及辅助交集在整条轨迹上同时保持。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.IsIHOCBFWith.stays`](../ILeanSafeAutonomyCBF/HOCBF/IntegralSafety.lean#L53) |
| 适用限制 | 对给定解成立，无需由上确界构造控制器。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-012"></a>

### IHOCBF-012 · 增广主约束与输入界的联合不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance with the auxiliary chains |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定理 3.3（印刷第 27 页，PDF 第 44 页）的条件版 · 覆盖 [定理 3.3](Chapter3Coverage.md#thm-3-3) |
| 数学假设 | 证书及保号条件同 [IHOCBF-011](#ihocbf-011)，实际控制对所有联合初值出发的半轴解均合格。 |
| 数学结论 | 主交集与辅助交集在增广空间中的联合区域前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.IsIHOCBFWith.jointInvariant`](../ILeanSafeAutonomyCBF/HOCBF/IntegralSafety.lean#L69) |
| 适用限制 | 不覆盖只满足主约束而缺失辅助初值的状态。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-013"></a>

### IHOCBF-013 · 安全增广解投影为合法原系统解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection to a safe admissible plant solution |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定理 3.3（印刷第 27 页，PDF 第 44 页）的条件版 · 覆盖 [定理 3.3](Chapter3Coverage.md#thm-3-3) |
| 数学假设 | 同 [IHOCBF-011](#ihocbf-011)，重构映射与原输入域相容。 |
| 数学结论 | 原分量满足原动力学，且全部时刻原输出非负、重构控制属于原输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.IsIHOCBFWith.project`](../ILeanSafeAutonomyCBF/HOCBF/IntegralSafety.lean#L78) |
| 适用限制 | 重构控制使用这条解的辅助状态。不能直接扩大到任意原初值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-014"></a>

### IHOCBF-014 · 覆盖全部原解时的安全集前向不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Plant invariance under compatible solution lifts |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定理 3.3（印刷第 27 页，PDF 第 44 页）的条件版 · 覆盖 [定理 3.3](Chapter3Coverage.md#thm-3-3) · [库内调用](../Examples/CompactIntegral.lean#L217)与[下游调用](../integration/Downstream/IntegralDemo/Model.lean#L267) |
| 数学假设 | 证书和增益满足比较条件。固定原反馈的每条安全初值解均有满足联合初值、控制一致和实际约束的增广提升。 |
| 数学结论 | 原安全集前向不变，且原控制沿全部此类解合法。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.IsIHOCBFWith.forwardInvariant_of_lifts`](../ILeanSafeAutonomyCBF/HOCBF/IntegralSafety.lean#L94) |
| 适用限制 | 提升为充分条件。未由单向投影推断覆盖，见[反例四十三](Assumptions.md#case-43)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-015"></a>

### IHOCBF-015 · 增广直达系数的自治与时变表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Autonomous and time-dependent direct rows |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5（印刷第 27 页，PDF 第 44 页）的项目加强条件 · 覆盖 [指定直达通道](Chapter3Coverage.md#direct-channels) |
| 数学假设 | 给定扩展、输出、阶数 m、时刻、增广状态和直达方向 n。 |
| 数学结论 | 自治输出沿增广漂移迭代 m−1 次后在 (n,0) 上的输入系数，等于时变接口在同一状态和时刻算出的值。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.directRow_eq`](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L43) |
| 适用限制 | 仅改写同一增广系统的表示。未比较原系统与增广系统的系数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-016"></a>

### IHOCBF-016 · 直达决策沿提升方向的重构增量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical increment along a lifted direction |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5（印刷第 27 页，PDF 第 44 页）的项目加强条件 · 覆盖 [指定直达通道](Chapter3Coverage.md#direct-channels) |
| 数学假设 | 固定扩展满足指定通道保留条件，指定方向为 dⱼ，提升为 ℓⱼ。 |
| 数学结论 | 把 n 改为 n+cℓⱼ 且固定辅助状态 z，重构输入 Rn+Jz 的增量恰为 cdⱼ。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.PreservesDirectChannels.reconstruct_add`](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L53) |
| 适用限制 | 只使用保留条件中的重构等式。扰动前后的输入合法性另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-017"></a>

### IHOCBF-017 · 每个保留方向的增广相对阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Augmented degree of each preserved channel |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5（印刷第 27 页，PDF 第 44 页）的项目加强条件 · 覆盖 [指定直达通道](Chapter3Coverage.md#direct-channels) |
| 数学假设 | 同一扩展有 m 阶固定证书，且各指定方向有提升，增广末级系数处处非零。 |
| 数学结论 | 增广输出沿每个 (ℓⱼ,0) 在全空间的通道相对阶为 m，低阶消失和可微性来自公共主链。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.PreservesDirectChannels.channelDegree`](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L60) |
| 适用限制 | 必须检查各列的末级系数。只检查整行无法推出，见[反例四十七](Assumptions.md#dropped-direct-channel)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-018"></a>

### IHOCBF-018 · 保留方向在递推末层首次出现

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First nonzero recursive row on a lifted channel |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5（印刷第 27 页，PDF 第 44 页）的项目加强条件 · 覆盖 [指定直达通道](Chapter3Coverage.md#direct-channels) |
| 数学假设 | 固定证书与保留条件作用于同一扩展和输出。时刻 t ≥ a，层号 i < m。 |
| 数学结论 | 递推函数 ψᵢ 的输入行在 (ℓⱼ,0) 上非零，当且仅当 i+1=m。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.PreservesDirectChannels.recursive_ne_zero_iff`](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L75) |
| 适用限制 | 逐列判定灵敏度，未给出其符号、统一下界或印刷式的系数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-019"></a>

### IHOCBF-019 · 不同直达扰动产生不同末级值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Distinct terminal values under direct perturbations |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5（印刷第 27 页，PDF 第 44 页）的项目加强条件 · 覆盖 [指定直达通道](Chapter3Coverage.md#direct-channels) |
| 数学假设 | 同一扩展满足固定证书与保留条件。固定 t ≥ a、状态、基准决策及辅助控制，两个标量不同。 |
| 数学结论 | 沿同一提升方向施加这两个标量扰动，实际增广递推的末级值不同。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.PreservesDirectChannels.value_ne`](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L89) |
| 适用限制 | 在决策空间上比较，未要求两点位于允许域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-020"></a>

### IHOCBF-020 · 允许域内的直达变化

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Direct variation within the joint decision domain |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5（印刷第 27 页，PDF 第 44 页）的项目加强条件 · 覆盖 [指定直达通道](Chapter3Coverage.md#direct-channels) |
| 数学假设 | 固定证书与保留条件成立，t ≥ a。基点属于 W.domain，存在非零步长使直达扰动留在 W.direct。 |
| 数学结论 | 可保持辅助决策不变，在同一联合域内找到沿指定提升方向的另一决策，其实际末级值不同。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.PreservesDirectChannels.exists_domain_variation`](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L103) |
| 适用限制 | 未要求两点都通过主行。W.domain 与 W.inputs 的差别见[调用示例](LibraryUsage.md#direct-channels)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-021"></a>

### IHOCBF-021 · 保留直达通道的加强版蕴含通用定义

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forgetting direct-channel evidence |
| 来源 | [第 3.4 节](BookMap.md#step-8)，定义 3.5（印刷第 27 页，PDF 第 44 页）的项目加强条件 · 覆盖 [指定直达通道](Chapter3Coverage.md#direct-channels) |
| 数学假设 | 给定相同的状态、决策和辅助空间，指定方向、区域、阶数与起始时刻满足加强版定义。 |
| 数学结论 | 沿用同一组阶数、扩展和增益，得到通用的 IsIHOCBF。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsChannelPreservingIHOCBF.toIsIHOCBF`](../ILeanSafeAutonomyCBF/HOCBF/DirectChannels.lean#L133) |
| 适用限制 | 反向一般不成立，见[一维决策空间的严格性证明](../Tests/DirectChannels.lean#L18)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-022"></a>

### IHOCBF-022 · 增广漂移对原输出的一次作用

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projected drift for a scalar auxiliary state |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.16)、(3.19)（印刷第 26–27 页，PDF 第 43–44 页）的二阶核查 · 覆盖 [直达系数](Chapter3Coverage.md#direct-coefficient) |
| 数学假设 | 扩展的辅助状态为实数，原输出 b 在全空间可微。 |
| 数学结论 | 令 H(x) 为原输出沿 J(1) 方向的输入系数。增广漂移作用于提升输出得到原漂移导数加 sH(x)。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.lieF_integralOutput`](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean#L53) |
| 适用限制 | 使用重构的线性性，不要求辅助动力学是积分器。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-023"></a>

### IHOCBF-023 · 二阶直达系数的混合导数修正

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Mixed derivative correction to the second-order direct coefficient |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.16)、(3.19)（印刷第 26–27 页，PDF 第 43–44 页）的二阶核查 · 覆盖 [直达系数](Chapter3Coverage.md#direct-coefficient) |
| 数学假设 | 标量辅助状态。原输出在全空间可微，原漂移导数与短通道系数 H 在 x 可微。 |
| 数学结论 | 沿决策方向 n，增广漂移算出的系数等于原漂移系数加 s 倍的混合 Lie 导数。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.augmentedDirect_eq`](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean#L64) |
| 适用限制 | 这里计算漂移迭代的输入行。递推行的对应还需 [IHOCBF-026](#ihocbf-026) 的条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-024"></a>

### IHOCBF-024 · 给定状态与方向的系数相等判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise equality of direct coefficients |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.16)、(3.19)（印刷第 26–27 页，PDF 第 43–44 页）的二阶核查 · 覆盖 [直达系数](Chapter3Coverage.md#direct-coefficient) |
| 数学假设 | 满足 [IHOCBF-023](#ihocbf-023) 的可微性条件，固定 x、辅助状态 s 与直达方向 n。 |
| 数学结论 | 两系数在 n 上相等，当且仅当 s 为零或 H 沿物理直达方向 Rn 的 Lie 导数为零。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.augmentedDirect_eq_original_iff`](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean#L80) |
| 适用限制 | 一个方向的相等不能代替整行相等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-025"></a>

### IHOCBF-025 · 辅助状态集合上的系数相等判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality across a set of auxiliary states |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.16)、(3.19)（印刷第 26–27 页，PDF 第 43–44 页）的二阶核查 · 覆盖 [直达系数](Chapter3Coverage.md#direct-coefficient) |
| 数学假设 | 满足 [IHOCBF-023](#ihocbf-023) 的可微性条件。固定原状态和方向，辅助状态集合含至少一个非零值。 |
| 数学结论 | 两系数在集合中每个辅助状态都相等，当且仅当该方向的混合导数为零。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.augmentedDirect_eq_original_on_iff`](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean#L88) |
| 适用限制 | 集合为空或只含零时，处处相等不要求混合导数消失。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-026"></a>

### IHOCBF-026 · 二阶递推直达行与增广漂移行一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive direct row from the augmented drift |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.16)、(3.19)（印刷第 26–27 页，PDF 第 43–44 页）的二阶核查 · 覆盖 [直达系数](Chapter3Coverage.md#direct-coefficient) |
| 数学假设 | 增广系统对提升输出具有起始于 a 的二阶主链，时刻 t ≥ a。 |
| 数学结论 | 递推函数 ψ₁ 的输入行在 (n,0) 上等于全增广漂移给出的直达系数。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.recursiveDirect_eq`](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean#L99) |
| 适用限制 | 使用链的末行一致性。未由原通道阶数直接推得此条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-027"></a>

### IHOCBF-027 · 固定同一决策的二阶末级值差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise gap after replacing only the direct coefficient |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.16)、(3.19)（印刷第 26–27 页，PDF 第 43–44 页）的二阶核查 · 覆盖 [直达系数](Chapter3Coverage.md#direct-coefficient) |
| 数学假设 | 满足 [IHOCBF-023](#ihocbf-023) 的可微性条件和 [IHOCBF-026](#ihocbf-026) 的主链与时间条件。 |
| 数学结论 | 固定状态、时刻与辅助控制，保留 n=0 的实际行值，仅改用原漂移直达系数。实际值减比较值得到 s 倍的方向混合导数。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.value_sub_originalDirectValue`](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean#L107) |
| 适用限制 | 比较值只隔离系数变化。该结论不确定未写明的其余项，也不比较上确界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-028"></a>

### IHOCBF-028 · 受限决策域内存在独立余项的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Direct-independent remainder on a restricted set |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.16)、(3.19)（印刷第 26–27 页，PDF 第 43–44 页）的二阶核查 · 覆盖 [直达系数](Chapter3Coverage.md#direct-coefficient) |
| 数学假设 | 满足 [IHOCBF-027](#ihocbf-027) 的条件。固定辅助控制和直达决策集合中的一个基点。 |
| 数学结论 | 存在与 n 无关的余项，使原漂移直达项加该余项在集合内处处还原实际值，当且仅当修正项在集合内恒等于基点处的值。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.exists_directIndependentOn_iff`](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean#L120) |
| 适用限制 | 基点不必为零。单点集合上可吸收非零修正，见[单点测试](../Tests/Counterexamples/DirectCoefficient.lean#L101)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-029"></a>

### IHOCBF-029 · 全决策空间中存在独立余项的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Direct-independent remainder on the whole decision space |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.16)、(3.19)（印刷第 26–27 页，PDF 第 43–44 页）的二阶核查 · 覆盖 [直达系数](Chapter3Coverage.md#direct-coefficient) |
| 数学假设 | 满足 [IHOCBF-027](#ihocbf-027) 的条件。在给定状态、时刻与辅助控制下量化所有直达决策。 |
| 数学结论 | 存在统一的实数余项使原漂移直达项还原实际值，当且仅当修正项对每个直达方向均为零。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.exists_directIndependent_iff`](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean#L140) |
| 适用限制 | 余项可以依赖状态、时间和辅助控制。允许它依赖直达决策时，本判据不适用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-030"></a>

### IHOCBF-030 · 短通道系数恒定时的末级值一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact value for a constant short-channel gain |
| 来源 | [第 3.4 节](BookMap.md#step-8)，式 (3.16)、(3.19)（印刷第 26–27 页，PDF 第 43–44 页）的二阶核查 · 覆盖 [直达系数](Chapter3Coverage.md#direct-coefficient) |
| 数学假设 | 原输出全空间可微，原漂移导数在 x 可微，H 全局恒定。二阶增广主链成立且 t ≥ a。 |
| 数学结论 | 对任意直达与辅助决策，实际末级值等于固定零输入截距、采用原漂移直达系数的比较值。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.value_eq_of_shortGain_const`](../ILeanSafeAutonomyCBF/HOCBF/DirectCoefficient.lean#L155) |
| 适用限制 | 恒定是充分条件。[反例四十八](Assumptions.md#case-48)说明状态相关系数可能改变同一决策的判定。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 3.4 节补充 · 物理输入界与完整辅助状态有界性

<a id="dyn-019"></a>

### DYN-019 · 半轴状态有界与轨迹像集有界等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State boundedness and the trajectory image on a ray |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | 轨迹 $y$ 取值于赋范加法交换群，起始时刻为 $a$。 |
| 数学结论 | 存在一个 $M$ 使所有 $t\ge a$ 满足 $\lVert y(t)\rVert\le M$，当且仅当 $y([a,\infty))$ 在 Mathlib 的度量意义下有界。 |
| Lean 声明 | [`SafeAutonomyCBF.isStateBoundedFrom_iff_isBounded_image`](../ILeanSafeAutonomyCBF/Dynamics/Boundedness.lean#L29) |
| 适用限制 | 按单条轨迹和起始时刻取界。没有量化一族初值的共同界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-020"></a>

### DYN-020 · 同一紧集内的轨迹在半轴上有界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Boundedness by containment in a compact set |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | 存在固定紧集 $K$，使每个 $t\ge a$ 都有 $y(t)\in K$。 |
| 数学结论 | 完整轨迹满足 `IsStateBoundedFrom y a`。 |
| Lean 声明 | [`SafeAutonomyCBF.isStateBoundedFrom_of_compact`](../ILeanSafeAutonomyCBF/Dynamics/Boundedness.lean#L34) |
| 适用限制 | 各时刻分别落在随时间变化的紧集中，尚不足以使用本条。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-021"></a>

### DYN-021 · 阈值外导数非正保证次水平集保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of a sublevel by a derivative test above its threshold |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | 初始 $V(y(a))\le c$。实值复合函数 $V\circ y$ 在半轴上有相对导数，且只要 $V(y(t))>c$，该导数就非正。 |
| 数学结论 | 每个 $t\ge a$ 都有 $V(y(t))\le c$。 |
| Lean 声明 | [`SafeAutonomyCBF.sublevel_stays_of_deriv_nonpos`](../ILeanSafeAutonomyCBF/Dynamics/Boundedness.lean#L40) |
| 适用限制 | 未要求在整个次水平集内下降，也未要求 $V$ 的次水平集有界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-022"></a>

### DYN-022 · 由有界次水平集与阈值外导数条件保证完整状态有界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A bounded sublevel criterion for state boundedness |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | [DYN-021](#dyn-021) 的初值和导数条件成立，且完整状态空间中的集合 $\{z:V(z)\le c\}$ 有界。 |
| 数学结论 | 该条轨迹的完整状态范数在半轴上有统一上界。 |
| Lean 声明 | [`SafeAutonomyCBF.isStateBoundedFrom_of_sublevel`](../ILeanSafeAutonomyCBF/Dynamics/Boundedness.lean#L52) |
| 适用限制 | 只需所用次水平集有界。结论不推出物理坐标满足指定的上下限，见[反例 42 的补充测试](../Tests/StateBoundedness.lean#L50)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-033"></a>

### IHOCBF-033 · 固定物理盒给出逐坐标的时间一致界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Coordinate bounds from a fixed physical box |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | 每个 $t\ge a$ 都有 $y(t)\in B.\mathrm{box}$。 |
| 数学结论 | 对每个通道 $j$，物理坐标 $B.\mathrm{coord}_j(y(t))$ 在时间上一致有界。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.coordinatesBoundedFrom_of_box`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L40) |
| 适用限制 | 上界可依赖 $j$。不控制映射未观测到的状态分量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-034"></a>

### IHOCBF-034 · 双侧高阶初值与实际选择保证物理坐标有界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical coordinate boundedness under paired auxiliary constraints |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | 所有辅助链成立，增益负侧保号。已有半轴解从双侧完整交集出发，实际反馈沿整条解满足同一组辅助输入约束。 |
| 数学结论 | 由 [IHOCBF-004](#ihocbf-004) 得到闭盒保持，并由此推出 `CoordinatesBoundedFrom`。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.HasChains.coordinatesBoundedFrom`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L45) |
| 适用限制 | 不能用物理初值严格在盒内替代一般高阶交集初值。该推论单独不能给出完整状态的界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-035"></a>

### IHOCBF-035 · 线性增益配对时上下两侧同层之和恒定

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Complementarity of the two levels under matched linear gains |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | 同一通道在生成受约束层时，两侧使用相同线性斜率 $c_{j,i}$，且 $i<m_j$ 为所考察层。 |
| 数学结论 | 上侧第 $i$ 层等于 $D_{j,i}$ 减下侧第 $i$ 层，其中 $D_{j,0}=h_j-l_j$，$D_{j,i+1}=c_{j,i}D_{j,i}$。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.HasPairedLinearGains.upper_eq`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L74) |
| 适用限制 | 这是递推表达式恒等式，末级增益不受这一配对条件限制。把表达式解释为沿解导数仍须有相应可微性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-036"></a>

### IHOCBF-036 · 双侧辅助交集等价于下侧各层落入闭盒

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A box description of the paired high-order intersection |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | 满足 `HasPairedLinearGains`，固定辅助系统、状态和时刻。 |
| 数学结论 | 状态属于双侧高阶交集，当且仅当下侧各受约束层的值同时属于对应的 $[0,D_{j,i}]$。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.HasPairedLinearGains.mem_region_iff`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L93) |
| 适用限制 | 盒位于各层取值空间。原状态空间中的原像可能无界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-037"></a>

### IHOCBF-037 · 辅助约束层取值盒的紧性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compactness of the product of level intervals |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | 按各通道阶数和尺度构造所有受约束层的实闭区间乘积。 |
| 数学结论 | `levelBox` 在乘积拓扑下紧，允许无限通道族。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.isCompact_levelBox`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L111) |
| 适用限制 | 紧性本身不保证非空，也不保证能由各层值恢复状态。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-038"></a>

### IHOCBF-038 · 从紧盒连续重构推出完整状态有界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State boundedness by continuous reconstruction from the level box |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | 线性增益配对。固定映射在整个闭盒上连续，且从每个 $t\ge a$ 的交集中任一状态的下侧各层值恢复该状态。给定轨迹始终留在交集。 |
| 数学结论 | 整条状态轨迹落在闭盒的同一紧像内，因此 `IsStateBoundedFrom y a`。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.HasLevelReconstruction.stateBoundedFrom`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L124) |
| 适用限制 | 逐点可逆不足以保证重构在闭盒上连续，见[反例 51](Assumptions.md#unbounded-51)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-039"></a>

### IHOCBF-039 · 双侧链保持与连续重构保证完整辅助状态有界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Bounded auxiliary state under paired chains and reconstruction |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | [IHOCBF-034](#ihocbf-034) 的轨迹与选择条件成立，另有配对线性增益和闭盒上的连续重构。 |
| 数学结论 | 由高阶交集保持及 [IHOCBF-038](#ihocbf-038) 得到完整辅助状态的半轴范数界。 |
| Lean 声明 | [`SafeAutonomyCBF.AuxiliaryBounds.HasChains.stateBoundedFrom_of_reconstruction`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L132) |
| 适用限制 | 给出充分条件，不断言所有有界系统都可用所选障碍层重构。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-040"></a>

### IHOCBF-040 · 联合初值下增广解的物理坐标有界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical coordinate boundedness along a joint solution |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | 固定 iHOCBF 证书，主链和辅助链负侧保号。增广半轴解从联合交集出发，同一实际决策全程合格。 |
| 数学结论 | 该增广解的辅助部分所指定的每个物理输入坐标，在半轴上一致有界。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.IsIHOCBFWith.coordinatesBoundedFrom`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L150) |
| 适用限制 | 不推出整个辅助状态或被控对象的状态范数有界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-041"></a>

### IHOCBF-041 · 联合保持和连续重构给出辅助部分的范数界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Bounded auxiliary component of a joint solution via reconstruction |
| 来源 | [第 3.4 节](BookMap.md#step-8)式 (3.15)、(3.17)–(3.19) 和定理 3.3（印刷第 25–27 页，PDF 第 42–44 页）的项目补充 · 覆盖 [辅助状态有界性](Chapter3Coverage.md#auxiliary-boundedness) |
| 数学假设 | [IHOCBF-040](#ihocbf-040) 的条件成立。辅助链满足配对线性增益条件，并存在统一的闭盒连续重构映射。 |
| 数学结论 | 对同一条增广解的完整辅助部分 $y_2$ 得到 `IsStateBoundedFrom y₂ a`。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.IsIHOCBFWith.auxiliaryStateBoundedFrom`](../ILeanSafeAutonomyCBF/HOCBF/AuxiliaryBoundedness.lean#L161) |
| 适用限制 | 不给出原系统状态范数的界，也不提供解的存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ihocbf-042"></a>

### IHOCBF-042 · 原系统最大阶由直达通道取得

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A direct channel attains the original maximum order |
| 来源 | [式 (3.15) 与定义 3.5](BookMap.md#step-8)（印刷第 25–27 页，PDF 第 42–44 页）的项目推论 · 覆盖 [定义 3.5](Chapter3Coverage.md#def-3-5) |
| 数学假设 | 给定 `S.IsIHOCBF Z N V b D dirs m a`，方向由 $\kappa\oplus\iota$ 标号，分别表示直达和积分通道。 |
| 数学结论 | 存在 $j:\kappa$，其原系统方向 `dirs (.inl j)` 在 $D$ 上具有通道阶 $m$。最大元属于阶数值域，积分通道的辅助阶为正，故不能在原系统中达到该最大阶。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsIHOCBF.exists_direct_channel`](../ILeanSafeAutonomyCBF/HOCBF/Integral.lean#L148) |
| 适用限制 | 单独给出固定扩展的 `W.IsIHOCBFWith` 不提供原通道族。原方向达到最大阶也不保证重构保留所有直达方向，见[区分测试](../Tests/ChannelMaximum.lean#L66)。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 高阶障碍条件与逐点二次规划

<a id="hqp-001"></a>

### HQP-001 · 固定决策的仿射约束判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of a fixed decision |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 固定输入域 D、一族仿射硬行、一个可松弛的仿射行和非负罚权。 |
| 数学结论 | 决策 (u, δ) 可行，当且仅当 u 在 D 中、满足全部硬行且软行残差不超过 δ。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean#L43) |
| 适用限制 | 只判定给定决策。输入代价无须是二次函数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-002"></a>

### HQP-002 · 自由松弛与联合可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Elimination of the free slack |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 松弛量可取任意实数，仅在软行中作为残差上界。 |
| 数学结论 | 逐点问题可行，当且仅当固定域与全部硬行有公共输入。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.isFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean#L50) |
| 适用限制 | 若给松弛量另加上界，反向推论可能失效。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-003"></a>

### HQP-003 · HOCBF 末级条件的仿射行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine row for the final HOCBF inequality |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 · 覆盖 [高阶 OCP](Chapter3Coverage.md#ocp) |
| 数学假设 | 固定时刻、状态、阶数和增益族，按完整递推计算末级控制系数。 |
| 数学结论 | 输入满足该仿射行，当且仅当 hocbfValue 非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_hocbfRow_iff`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean#L76) |
| 适用限制 | 单行只表示数值不等式，不含输入域、相对阶和低阶初值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-004"></a>

### HQP-004 · 将 CLF 残差接入软行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | CLF residual for the soft constraint |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 把第 2 章 relaxedCLFRow 的预设松弛取为零。 |
| 数学结论 | 线性项减去该行上界，恰好得到 clfValue。决策中的 δ 只加入一次。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.relaxedCLFRow_residual`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean#L83) |
| 适用限制 | 只给出代数恒等式，不推出指数稳定性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-005"></a>

### HQP-005 · HOCBF 逐点决策的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | HOCBF decision characterization |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 · 覆盖 [高阶 OCP](Chapter3Coverage.md#ocp) |
| 数学假设 | 指定主障碍、额外硬行与一条软行。 |
| 数学结论 | (u, δ) 可行，当且仅当 u 在 hocbfInputs 中、满足全部额外硬行且软行残差不超过 δ。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfQP_feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean#L91) |
| 适用限制 | 给定时刻的可行性不能保证保持区间内安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-006"></a>

### HQP-006 · HOCBF 逐点问题的可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a feasible HOCBF decision |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 软行使用无上界的自由松弛，所有障碍和输入限值保留为硬约束。 |
| 数学结论 | 存在可行决策，当且仅当 hocbfInputs 中有同一输入通过全部额外硬行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfQP_isFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean#L106) |
| 适用限制 | 各行各自有解不足以推出共用输入存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-007"></a>

### HQP-007 · 将辅助边界行提升到增广决策

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pullback of an auxiliary bound row |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 给定增广系统、辅助坐标及其上界或下界，按式 (3.18) 递推。 |
| 数学结论 | (n, ν) 满足该行，当且仅当 ν 使相应辅助 hocbfValue 非负。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.mem_auxiliaryRow_iff`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean#L146) |
| 适用限制 | 单行只检查该侧约束，不能代替两侧和所有坐标。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-008"></a>

### HQP-008 · iHOCBF 逐点决策的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integral HOCBF decision characterization |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 · 覆盖 [逐点取优](Chapter3Coverage.md#qp) |
| 数学假设 | 指定主障碍、全部辅助界、额外硬行和一条软行。 |
| 数学结论 | ((n, ν), δ) 可行，当且仅当 (n, ν) 属于 W.inputs，满足额外硬行且软行残差不超过 δ。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.ihocbfQP_feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean#L153) |
| 适用限制 | 只检查增广系统主行会遗漏辅助界，见[反例四十六](../Tests/Counterexamples/HOCBFQP.lean#L23)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-009"></a>

### HQP-009 · iHOCBF 逐点问题的可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a feasible integral HOCBF decision |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 所有硬行共享决策 (n, ν)，软行允许自由松弛。 |
| 数学结论 | 存在可行决策，当且仅当 W.inputs 中有同一对输入满足全部额外硬行。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.ihocbfQP_isFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean#L172) |
| 适用限制 | W.inputs 随辅助状态改变，不能用固定增广输入域代替。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-010"></a>

### HQP-010 · 重构原系统的合法输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Admissibility of the recovered physical input |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | iHOCBF 决策可行，当前辅助状态 z 在规定的盒内，增广映射满足输入相容性。 |
| 数学结论 | 重构的原输入 R n + J z 属于原系统输入域。 |
| Lean 声明 | [`SafeAutonomyCBF.IntegralExtension.ihocbfQP_admissible`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQP.lean#L184) |
| 适用限制 | 本结论使用当前 z，不能以 ν 代替 z，也不保证未来 z 留在盒内。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-011"></a>

### HQP-011 · 完整决策空间的硬行与软行表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine representation on the full decision space |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 输入域 D、仿射硬行和一条仿射软行给定。 |
| 数学结论 | 可行集等于 D 在第一投影下的原像与全部决策行的交。仅软行的松弛系数为 −1。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.feasibleSet_eq`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L36) |
| 适用限制 | 这里未要求 D 具有有限仿射描述。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-012"></a>

### HQP-012 · 凸输入域上的可行集凸性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convexity of the feasible set |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | D 凸，所有硬行和软行为仿射约束。 |
| 数学结论 | 完整决策可行集凸，允许无限多个硬行。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.convex`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L55) |
| 适用限制 | 凸性不保证可行集非空或目标函数凸。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-013"></a>

### HQP-013 · 有限仿射域上的二次规划判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic program on a polyhedral domain |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 · 覆盖 [逐点取优](Chapter3Coverage.md#qp) |
| 数学假设 | 输入空间有限维，D 有有限仿射描述，额外硬行有限，输入代价至多二次。 |
| 数学结论 | 合并域约束、硬行与软行后，得到有限维二次规划。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.isQP`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L62) |
| 适用限制 | 二次结构本身不能保证凸性或最优点存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-014"></a>

### HQP-014 · 全空间输入域的二次规划判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic program with unrestricted fixed domain |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 输入空间有限维，固定域为全空间，硬行有限，输入代价至多二次。 |
| 数学结论 | 完整问题是由硬行和一条软行描述的有限维二次规划。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.isQP_univ`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L84) |
| 适用限制 | 执行器上下界必须显式列入硬行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-015"></a>

### HQP-015 · 输入盒上的二次规划判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic program with box constraints |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 输入空间有限维，D 为有限坐标盒，硬行有限，输入代价至多二次。 |
| 数学结论 | 每个坐标加入上下两行后，完整问题是有限维二次规划。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.isQP_box`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L92) |
| 适用限制 | 一般线性坐标盒可能无界，不能单由有限描述推出紧性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-016"></a>

### HQP-016 · 硬约束输入集的闭性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closedness of the hard input set |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 固定输入域闭，各硬行为连续仿射不等式。 |
| 数学结论 | 满足全部硬约束的输入集闭。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.isClosed_hard`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L109) |
| 适用限制 | 闭性不保证有界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-017"></a>

### HQP-017 · 硬约束输入集紧时的最优解存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment on compact hard inputs |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 · 覆盖 [逐点取优](Chapter3Coverage.md#qp) |
| 数学假设 | 硬约束输入集紧，问题可行，输入代价连续，罚权非负。 |
| 数学结论 | 完整问题存在全局最优决策，即使固定域无界。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.hasOptimum_of_compact_hard`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L114) |
| 适用限制 | 先消去松弛再取极小值，无须假设含松弛的可行集紧。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-018"></a>

### HQP-018 · 固定输入域紧时的最优解存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment on a compact fixed domain |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 固定输入域紧，问题可行，输入代价连续，罚权非负。 |
| 数学结论 | 硬约束保留紧性，完整问题存在全局最优决策。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.hasOptimum`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L121) |
| 适用限制 | 允许零罚权，最优松弛未必唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-019"></a>

### HQP-019 · 一般输入代价与松弛罚项的凸性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convexity of the penalized objective |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 输入代价在 D 上凸，松弛平方项罚权非负。 |
| 数学结论 | 完整代价在可行集上凸。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.convexOn_cost`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L137) |
| 适用限制 | 允许输入代价非二次，不能由此判定为二次规划。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-020"></a>

### HQP-020 · 正罚权下完整代价的严格凸性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict convexity of the penalized objective |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | 输入代价在 D 上严格凸，松弛平方项罚权严格为正。 |
| 数学结论 | 完整代价在可行集上严格凸，包括输入相同、松弛不同的决策对。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.strictConvexOn_cost`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L149) |
| 适用限制 | 冻结物理力后的瞬时代价可能不随力变化率改变，需另查严格凸性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-021"></a>

### HQP-021 · 硬约束输入集紧时的唯一最优解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique optimum on compact hard inputs |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 · 覆盖 [逐点取优](Chapter3Coverage.md#qp) |
| 数学假设 | 硬约束输入集紧且问题可行，输入代价连续、在 D 上严格凸，罚权为正。 |
| 数学结论 | 存在唯一全局最优决策，允许固定输入域无界。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.hasUniqueOptimum_of_compact_hard`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L167) |
| 适用限制 | 只断言单个状态的最优决策唯一，不保证最优反馈连续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-022"></a>

### HQP-022 · 固定输入域紧时的唯一最优解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique optimum on a compact fixed domain |
| 来源 | [第 3.5 节](BookMap.md#step-8)（印刷第 28–29 页，PDF 第 45–46 页）的项目推论 |
| 数学假设 | D 紧且问题可行，输入代价连续、在 D 上严格凸，罚权为正。 |
| 数学结论 | 完整输入和松弛量组成的全局最优决策存在且唯一。 |
| Lean 声明 | [`SafeAutonomyCBF.BarrierQP.hasUniqueOptimum`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFQPGeometry.lean#L174) |
| 适用限制 | 逐点唯一性不能直接推出闭环适定性或采样间安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 高阶采样控制与保持区间安全

<a id="hsd-001"></a>

### HSD-001 · 由时间 Lipschitz 界建立保持段裕度

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hold margin from a Lipschitz time trace |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 |
| 数学假设 | 保持决策下，实际约束行 $r(t)$ 在 $[a,d]$ 上有 Lipschitz 常数 $L$，且 $r(a)\ge L(d-a)$。 |
| 数学结论 | 行值从更新时刻起的下降量不超过 $L(t-a)$，初始裕度足以覆盖这一上界。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.HasHoldMargin.of_lipschitz`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L35) |
| 适用限制 | 需要沿实际轨迹的时间变化界。单独的状态 Lipschitz 常数仍需结合状态运动与显式时间变化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-002"></a>

### HSD-002 · 保持段内的约束行非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative row throughout a hold |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 |
| 数学假设 | $L\ge 0$，$r(a)\ge L(d-a)$，对每个 $t\in[a,d]$ 有 $r(t)\ge r(a)-L(t-a)$。 |
| 数学结论 | $r(t)\ge0$ 对整个闭区间成立，包括右端点。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.HasHoldMargin.nonneg`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L44) |
| 适用限制 | 单个采样时刻的可行性不提供损失上界。该判据是充分条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-003"></a>

### HSD-003 · 时变安全集的逐段拼接

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Concatenation of time-dependent safety certificates |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 |
| 数学假设 | 时钟覆盖目标时间集，分段解在端点相接，初值属于 $C(t_0)$，每段从左端安全可推出全段安全。 |
| 数学结论 | 拼接后的状态在目标时间集上逐时属于 $C(t)$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsExecution.safe_of_time_step`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L54) |
| 适用限制 | 时钟覆盖范围以外无结论。该结论不要求切换点两侧导数相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-004"></a>

### HSD-004 · 沿保持轨迹建立逐段比较条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local comparison on held trajectories |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 |
| 数学假设 | 给定合法保持执行。对每个保持段 $n$、每个 $i<m$ 和 $t\in[t_n,t_{n+1}]$，时空函数 $\psi_i$ 在 $(t,x_n(t))$ 处可微（`DifferentiableAt`）。当 $i+1<m$ 时，该层输入系数在这些点为零。各层增益在负半轴非正。 |
| 数学结论 | 每段从完整交集出发并沿段满足 HOCBF 允许输入条件，即可保持完整交集。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.PreservesHOCBF.of_sign`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L83) |
| 适用限制 | 末级输入系数允许退化。该比较结果不保证退化点存在可行输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-005"></a>

### HSD-005 · 逐段复用既有 HOCBF 链

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reuse of a certified chain on later intervals |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 |
| 数学假设 | 给定合法保持执行，自首个采样时刻起有 HOCBF 链证书，各级增益在负半轴非正。 |
| 数学结论 | 该证书为所有后续保持段提供从初始交集和沿段允许输入到全段交集的推理规则。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.PreservesHOCBF.of_chain`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L93) |
| 适用限制 | 证书沿原时间轴使用。实际输入仍需逐段检验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-006"></a>

### HSD-006 · HOCBF 保持执行的采样间安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Intersample HOCBF safety |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 |
| 数学假设 | 合法保持执行覆盖目标时间集，初始状态满足所有低层条件，每段有比较规则且同一保持输入沿闭段均满足 HOCBF 行。 |
| 数学结论 | 拼接状态在目标时间集内始终属于时变 HOCBF 交集。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.safe_of_hocbf`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L103) |
| 适用限制 | 逐点 QP 的候选决策必须与实际执行的决策相同。只在更新点满足行约束不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-007"></a>

### HSD-007 · 由采样裕度得到 HOCBF 安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | HOCBF safety from per-step reserves |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 · 覆盖 [采样执行](Chapter3Coverage.md#sampling) |
| 数学假设 | 合法保持执行、`τ.Covers I`、完整主链初值与逐段比较规则。记 $r_n(t)$ 为第 $n$ 段沿实际状态 `x n t`、以该段决策 `u n` 计算的末级行值。给定各段的 $L_n\ge0$、采样裕度 $r_n(t_n)\ge L_n(t_{n+1}-t_n)$ 和沿实际轨迹的下降界 $r_n(t)\ge r_n(t_n)-L_n(t-t_n)$，覆盖整个闭段。 |
| 数学结论 | 直接返回 `∀ t ∈ I, τ.stitch x t ∈ S.hocbfRegion b α m t`，即拼接状态逐时属于主链交集。[调用验证](../Tests/HeldSafety.lean#L172)。 |
| 中间事实 | 用三项估计构造 `HasHoldMargin`，由 [HSD-002](#hsd-002) 得[主行非负](../Tests/HeldSafety.lean#L138)。再结合 `hx.inputs n` 得到[保持输入属于 `S.hocbfInputs`](../Tests/HeldSafety.lean#L149)，可供 [HSD-006](#hsd-006) 使用。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.safe_of_hocbf_margin`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L113) |
| 适用限制 | 下降界须在推断安全之前独立成立。未给出统一采样周期。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-008"></a>

### HSD-008 · 保持增广决策时的原系统与辅助方程

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection of held augmented dynamics |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 · 覆盖 [采样执行](Chapter3Coverage.md#sampling) · [库内调用](../Tests/HeldEquations.lean#L28)与[下游调用](../integration/Downstream/IntegralDemo/Held.lean#L72) |
| 数学假设 | 给定增广保持执行，直接控制与辅助控制在每段内固定。 |
| 数学结论 | 在每个左闭右开区间，原分量满足输入 $R u_n+Jz(t)$ 下的原系统方程，辅助分量满足保持辅助控制下的辅助方程。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.solution_hold_project`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L136) |
| 适用限制 | 积分通道 $Jz(t)$ 可以持续变化。原输入合法性另需辅助状态界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-009"></a>

### HSD-009 · iHOCBF 主链与辅助链联合采样间安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint intersample safety for integral HOCBFs |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 |
| 数学假设 | 增广保持执行覆盖目标时间集，主链和所有辅助链完整初始化，有主链逐段比较规则和带符号条件的辅助链证书。同一增广决策沿闭段满足主行及所有辅助行。 |
| 数学结论 | 拼接状态逐时属于主链与辅助链的联合交集。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.safe_of_ihocbf`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L145) |
| 适用限制 | 辅助域随状态变化。仅通过增广主行不能代替两侧输入界的检验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-010"></a>

### HSD-010 · 主行与双侧辅助行分别预留裕度

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Separate reserves for main and auxiliary rows |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 · 覆盖 [采样执行](Chapter3Coverage.md#sampling) |
| 数学假设 | 同 [HSD-009](#hsd-009) 的增广执行、时钟覆盖、联合初值、主链比较规则及辅助链与符号条件。每段主行及每个通道的上、下界行各给出 `HasHoldMargin`。 |
| 数学结论 | 直接返回 `∀ t ∈ I, τ.stitch y t ∈ W.jointRegion g α m t`，即拼接增广状态逐时属于联合交集。[调用验证](../Tests/HeldSafety.lean#L179)。 |
| 中间事实 | 分别用 [HSD-002](#hsd-002) 得[主行](../Tests/HeldSafety.lean#L138)和[各通道的上、下界行](../Tests/HeldSafety.lean#L143)非负。再结合 `hx.inputs n` 的两项输入约束，得到[同一决策属于 `W.inputs`](../Tests/HeldSafety.lean#L153)，可供 [HSD-009](#hsd-009) 使用。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.safe_of_ihocbf_margin`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L162) |
| 适用限制 | 各行可有不同的下降率，但必须使用同一个增广决策。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-011"></a>

### HSD-011 · 增广保持执行的输出安全与原输入合法性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Output safety and admissibility of reconstructed controls |
| 来源 | [第 3.5 节](BookMap.md#step-8)采样执行的项目补充判据 · 覆盖 [采样执行](Chapter3Coverage.md#sampling) |
| 数学假设 | 给定增广保持执行，主链和各辅助链均为正阶，拼接状态在目标时间集上位于联合交集，通道重构与输入界相容。 |
| 数学结论 | 原状态满足 $b(x)\ge0$，重构控制 $R u_n+Jz(t)$ 属于原输入集，切换时使用新决策。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.project_safe`](../ILeanSafeAutonomyCBF/Synthesis/HeldSafety.lean#L178) |
| 适用限制 | 仅针对该条增广执行的投影，不推出任意原系统解都有对应增广执行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-012"></a>

### HSD-012 · 覆盖时刻所在活动段的两条投影方程

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projected dynamics on the active interval at a covered time |
| 来源 | [第 3 章](BookMap.md#step-8)第 3.5 节与定理 3.3 的采样执行补充 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | 给定增广保持执行、目标集 $I$ 的覆盖和 $t\in I$。 |
| 数学结论 | $t$ 位于选中的半开段，原分量与辅助分量在该段分别满足重构原输入和保持辅助输入下的动力学。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.solution_project_on`](../ILeanSafeAutonomyCBF/Synthesis/HeldProjection.lean#L30) |
| 适用限制 | 按段解释解方程。原输入约束与输出安全另见 [HSD-014](#hsd-014)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-013"></a>

### HSD-013 · 切换时用旧段末状态和新决策重构输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reconstructing the new input at a switch |
| 来源 | [第 3 章](BookMap.md#step-8)第 3.5 节与定理 3.3 的采样执行补充 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | 给定增广保持执行和段号 $n$。 |
| 数学结论 | 在 $s=t_{n+1}$，拼接状态等于旧段末状态，保持决策为 $v_{n+1}$，原输入等于 $R(v_{n+1})_1+J(y_n(s))_2$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.project_at_switch`](../ILeanSafeAutonomyCBF/Synthesis/HeldProjection.lean#L42) |
| 适用限制 | 状态衔接允许命令跳变，未要求两侧导数相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hsd-014"></a>

### HSD-014 · 带时间覆盖的增广执行安全投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety projection of a covered augmented execution |
| 来源 | [第 3 章](BookMap.md#step-8)第 3.5 节与定理 3.3 的采样执行补充 · 覆盖 [正阶输出与执行投影](Chapter3Coverage.md#covered-projection) |
| 数学假设 | 增广保持执行覆盖 $I$，主链及各辅助链均为正阶，拼接状态在 $I$ 上逐时属于联合交集。 |
| 数学结论 | 对每个 $t\in I$，同时给出索引对应的活动段成员关系、$b(x(t))\ge0$ 和重构原输入属于 $U$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.project_safe_on`](../ILeanSafeAutonomyCBF/Synthesis/HeldProjection.lean#L53) |
| 适用限制 | [HSD-011](#hsd-011) 单独给出后两项。此处要求实际时间覆盖，仅投影给定执行，不推出任意原解可提升。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 4.1 节 · 单行裕度与罚权

<a id="con-019"></a>

### CON-019 · 给定裕度的可达性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment of an affine slack threshold |
| 来源 | [§4.1 · 输入盒与单行裕度](Chapter4Coverage.md#row)，项目推导 |
| 数学假设 | 输入域非空且紧，给定实数阈值 δ。 |
| 数学结论 | 最大裕度至少为 δ 当且仅当某个合法输入的仿射余量至少为 δ。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.le_margin_iff`](../ILeanSafeAutonomyCBF/Constraints/BoxSupport.lean#L37) |
| 适用限制 | 取值性依赖紧性和仿射行的连续性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-020"></a>

### CON-020 · 单条仿射约束的精确可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility by nonnegative margin |
| 来源 | [§4.1 · 输入盒与单行裕度](Chapter4Coverage.md#row)，项目推导 |
| 数学假设 | 输入域非空且紧。 |
| 数学结论 | 输入域与该行的允许集相交当且仅当最大裕度非负。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.feasible_iff_margin_nonneg`](../ILeanSafeAutonomyCBF/Constraints/BoxSupport.lean#L46) |
| 适用限制 | 零裕度允许边界接触。多条硬约束仍需同一个输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-021"></a>

### CON-021 · 按系数符号选择合法顶点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Admissibility of the minimizing corner |
| 来源 | [§4.1 · 输入盒与单行裕度](Chapter4Coverage.md#row)，项目推导 |
| 数学假设 | 欧氏输入盒具有有限个坐标，逐坐标下界不超过上界。 |
| 数学结论 | 线性系数非负时选下端点，负时选上端点，所得向量属于盒。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.minCorner_mem`](../ILeanSafeAutonomyCBF/Constraints/BoxSupport.lean#L63) |
| 适用限制 | 零系数处选择下端点，无须唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-022"></a>

### CON-022 · 欧氏输入盒上的单行最大裕度

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact affine margin on a Euclidean box |
| 来源 | [§4.1 · 输入盒与单行裕度](Chapter4Coverage.md#row)，项目推导 |
| 数学假设 | 有限维欧氏输入盒逐坐标有序。 |
| 数学结论 | 最大裕度等于在最小化线性项的顶点上计算的余量。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.margin_euclidean`](../ILeanSafeAutonomyCBF/Constraints/BoxSupport.lean#L71) |
| 适用限制 | 允许退化坐标。一般线性投影给出的输入盒需要另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-023"></a>

### CON-023 · 含空盒情形的顶点判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Corner criterion including empty boxes |
| 来源 | [§4.1 · 输入盒与单行裕度](Chapter4Coverage.md#row)，项目推导 |
| 数学假设 | 有限维欧氏输入盒，端点任意。 |
| 数学结论 | 单行可行等价于上下界有序且指定顶点余量非负。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.feasible_euclidean_iff`](../ILeanSafeAutonomyCBF/Constraints/BoxSupport.lean#L90) |
| 适用限制 | 空盒必须单独排除，不能只计算候选顶点的余量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-023"></a>

### HQP-023 · 高阶仿射行余量与递推值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Slack of the recursive HOCBF row |
| 来源 | [§4.1 · 输入盒与单行裕度](Chapter4Coverage.md#row)，项目推导 |
| 数学假设 | 指定输出、增益、阶数、时空点和输入。 |
| 数学结论 | 上界减线性项等于实际递推末行值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfRow_slack`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFMargin.lean#L21) |
| 适用限制 | 代数恒等式不检验相对阶、增益或输入合法性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-024"></a>

### HQP-024 · 高阶单行可行与非负裕度

| 属性 | 内容 |
| --- | --- |
| 英文名称 | HOCBF input feasibility by exact margin |
| 来源 | [§4.1 · 输入盒与单行裕度](Chapter4Coverage.md#row)，项目推导 |
| 数学假设 | 系统输入域非空且紧。 |
| 数学结论 | 存在合法输入使递推末行非负当且仅当该行最大裕度非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfInputs_nonempty_iff_margin`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFMargin.lean#L27) |
| 适用限制 | 不涉及其余硬行与代价最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="hqp-025"></a>

### HQP-025 · 高阶控制约束的输入盒顶点检验

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Euclidean corner test for the HOCBF row |
| 来源 | [§4.1 · 输入盒与单行裕度](Chapter4Coverage.md#row)，项目推导 |
| 数学假设 | 系统输入域等于给定有限维欧氏盒。 |
| 数学结论 | 可行当且仅当端点有序且在该行所选顶点上递推值非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfInputs_euclidean_iff`](../ILeanSafeAutonomyCBF/Synthesis/HOCBFMargin.lean#L35) |
| 适用限制 | 最优顶点可随状态和罚权变化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-001"></a>

### PEN-001 · 罚权保持 K 类的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Class K under weighting |
| 来源 | [§4.1 · 式 (4.1)](Chapter4Coverage.md#penalty) |
| 数学假设 | 原增益在 D 上满足 ClassKOn，D 内有两个严格有序的点。 |
| 数学结论 | 乘以罚权后仍满足 ClassKOn 当且仅当该罚权严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.ClassKOn.penaltyGain_iff`](../ILeanSafeAutonomyCBF/Feasibility/Penalty.lean#L30) |
| 适用限制 | 单点域上严格单调可能空真。此处不判定整个递推的正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-002"></a>

### PEN-002 · 自主系统罚权递推

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Weighted autonomous recursion |
| 来源 | [§4.1 · 式 (4.1)](Chapter4Coverage.md#penalty) |
| 数学假设 | 给定自主系统、状态输出、增益族和权重序列。 |
| 数学结论 | 下一层为当前层的漂移 Lie 导数加该层增益与罚权的乘积。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.autonomousPsi_penalty_succ`](../ILeanSafeAutonomyCBF/Feasibility/Penalty.lean#L51) |
| 适用限制 | Lean 的下标 i 对应原书第 i+1 个罚权。求值等式本身不要求权重非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-003"></a>

### PEN-003 · 使用零罚权排除高阶增益证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A zero weight rules out the chain certificate |
| 来源 | [§4.1 · 式 (4.1)](Chapter4Coverage.md#penalty) |
| 数学假设 | 某个索引 i 小于阶数 m 且该权重为零。 |
| 数学结论 | 该组加权增益不满足 HasHOCBFChain 的两种可选增益条件。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.not_hasHOCBFChain_of_zero_penalty`](../ILeanSafeAutonomyCBF/Feasibility/Penalty.lean#L59) |
| 适用限制 | 结论针对给定增益族，其他增益仍有可能有效。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-004"></a>

### PEN-004 · 零罚权下各层退化为漂移迭代

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unweighted drift iterates at zero penalty |
| 来源 | [§4.1 · 式 (4.1)](Chapter4Coverage.md#penalty) |
| 数学假设 | 全零罚权，输出可含显式时间。 |
| 数学结论 | 第 i 层函数等于 i 次时空漂移全导数。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfPsi_zero_penalty`](../ILeanSafeAutonomyCBF/Feasibility/Penalty.lean#L71) |
| 适用限制 | 不包含实际控制输入项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-005"></a>

### PEN-005 · 全零罚权的递推末行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive input value at zero penalty |
| 来源 | [§4.1 · 式 (4.1)](Chapter4Coverage.md#penalty) |
| 数学假设 | 自主输出，所有权重为零。 |
| 数学结论 | 递推末行等于 m 阶漂移项加首个控制项。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfValue_zero_penalty`](../ILeanSafeAutonomyCBF/Feasibility/Penalty.lean#L81) |
| 适用限制 | 表达式恒等不替代正相对阶和可微性验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-006"></a>

### PEN-006 · 全零罚权消去展开式修正项

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Cancellation in the printed autonomous row |
| 来源 | [§4.1 · 式 (4.1)](Chapter4Coverage.md#penalty) |
| 数学假设 | 自主输出，所有权重为零。 |
| 数学结论 | 式 (3.8) 中各个增益迭代项及末级增益均消失，得到与 PEN-005 相同的行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.autonomousValue_zero_penalty`](../ILeanSafeAutonomyCBF/Feasibility/Penalty.lean#L100) |
| 适用限制 | 正权情形需另核展开式与递推值的一致性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-007"></a>

### PEN-007 · 输入项的双侧全局估计

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global lower and upper input bounds |
| 来源 | [§4.1 · 全局上下界](Chapter4Coverage.md#extrema) |
| 数学假设 | 负控制项值域上下有界，给定域内状态和合法输入。 |
| 数学结论 | 负控制项落在 Umin 与 Umax 之间。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.penaltyLoad_bounds`](../ILeanSafeAutonomyCBF/Feasibility/Extrema.lean#L47) |
| 适用限制 | 只给出界，无须极值点。定理 4.1 的证明只用上界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-008"></a>

### PEN-008 · 全局上下界与跨状态比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global extrema and cross-state comparison |
| 来源 | [§4.1 · 全局上下界](Chapter4Coverage.md#extrema) |
| 数学假设 | 状态域与输入域非空，负控制项有上界，漂移项有下界。 |
| 数学结论 | Umax ≤ Fmin 等价于任意状态输入对的负控制项均不超过任意域内状态的漂移项。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.penaltyUmax_le_Fmin_iff`](../ILeanSafeAutonomyCBF/Feasibility/Extrema.lean#L55) |
| 适用限制 | 两处状态可不同，比同一状态下存在某个输入的要求更强。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-009"></a>

### PEN-009 · 全零罚权下的单输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact input test at zero penalty |
| 来源 | [§4.1 · 定理 4.1](Chapter4Coverage.md#zero) |
| 数学假设 | 自主输出，给定状态、时刻和输入。 |
| 数学结论 | 输入合法且满足两种末行，当且仅当输入合法且负控制项不超过漂移项。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.zero_penalty_input_iff`](../ILeanSafeAutonomyCBF/Feasibility/Zero.lean#L38) |
| 适用限制 | 用于非负权的代数命题，不构成 HOCBF 证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-010"></a>

### PEN-010 · 定理 4.1 的全域逐输入结论

| 属性 | 内容 |
| --- | --- |
| 英文名称 | All admissible inputs at zero weight |
| 来源 | [§4.1 · 定理 4.1](Chapter4Coverage.md#zero) |
| 数学假设 | 区域上有相对阶证书，负控制项上有界、漂移项下有界，Umax ≤ Fmin。 |
| 数学结论 | 全零权下每个域内状态的每个合法输入都满足两种末行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.zero_penalty_of_extrema`](../ILeanSafeAutonomyCBF/Feasibility/Zero.lean#L47) |
| 适用限制 | 给定输入必须合法。要得到存在性还需输入集非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-011"></a>

### PEN-011 · 推论 4.1 的零输入见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero input as an explicit witness |
| 来源 | [§4.1 · 推论 4.1](Chapter4Coverage.md#corollary) |
| 数学假设 | 零输入合法，给定状态的 m 阶漂移项非负。 |
| 数学结论 | 全零权下零输入同时满足递推与展开末行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.zero_penalty_of_zero_input`](../ILeanSafeAutonomyCBF/Feasibility/Zero.lean#L57) |
| 适用限制 | 无需对其余输入取极值。没有固定初值的高阶成员保证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-012"></a>

### PEN-012 · 定理 4.1 的非负罚权存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative penalties from separated extrema |
| 来源 | [§4.1 · 定理 4.1](Chapter4Coverage.md#zero) |
| 数学假设 | 正相对阶，输入集非空，负控制项上有界、漂移项下有界，Umax ≤ Fmin，给定 ε > 0。 |
| 数学结论 | 存在统一权重向量，前 m 个分量均落在 [0, ε) 内，对其高阶交集中全部域内初值，存在合法输入同时满足递推与展开末行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.exists_nonneg_penalty_of_extrema`](../ILeanSafeAutonomyCBF/Feasibility/Zero.lean#L65) |
| 适用限制 | 全零提供见证。严格正版本见[反例 59](Assumptions.md#penalty-59)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-013"></a>

### PEN-013 · 推论 4.1 的非负罚权存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative penalties with zero input |
| 来源 | [§4.1 · 推论 4.1](Chapter4Coverage.md#corollary) |
| 数学假设 | 正相对阶，零输入合法，m 阶漂移项在状态域上非负，给定 ε > 0。 |
| 数学结论 | 存在统一权重向量，前 m 个分量均落在 [0, ε) 内，对其高阶交集中的每个域内初值满足两种末行的逐点可行性。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.exists_nonneg_penalty_of_zero_input`](../ILeanSafeAutonomyCBF/Feasibility/Zero.lean#L77) |
| 适用限制 | 直接用零输入，无需定理的全局比较。严格正版本见[反例 58](Assumptions.md#penalty-58)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-014"></a>

### PEN-014 · 紧域上随罚权变化的交集统一可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform feasibility on moving regions |
| 来源 | [§4.1 · 严格正罚权的补充条件](Chapter4Coverage.md#positive)，项目推导 |
| 数学假设 | 固定时空域紧，零权处各层与固定输入末行联合连续，零权交集中的每点有严格可行输入。 |
| 数学结论 | 存在零权邻域，域内属于各自加权交集的点均有合法输入使递推末行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.eventually_penalty_feasible`](../ILeanSafeAutonomyCBF/Feasibility/Positive.lean#L44) |
| 适用限制 | 见证输入可随点改变。只涉及递推值，不保留指定初值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-015"></a>

### PEN-015 · 小罚权下保持指定初值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Retention of a strict initial point |
| 来源 | [§4.1 · 严格正罚权的补充条件](Chapter4Coverage.md#positive)，项目推导 |
| 数学假设 | 指定点处各初值层随罚权在零处连续，且零权时各层严格为正。 |
| 数学结论 | 零权的某邻域内该点始终属于加权交集。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.eventually_mem_penalty_region`](../ILeanSafeAutonomyCBF/Feasibility/Positive.lean#L64) |
| 适用限制 | 不含末行。等号处需要另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-016"></a>

### PEN-016 · 保留给定初值的统一严格正罚权

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive common weight retaining a prescribed point |
| 来源 | [§4.1 · 严格正罚权的补充条件](Chapter4Coverage.md#positive)，项目推导 |
| 数学假设 | 满足 PEN-014 条件，域内给定点的零权初值层严格为正，指定正上限。 |
| 数学结论 | 存在小于上限的共同正权，保留该点，且在变化交集与固定域相交处逐点存在合法输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.exists_positive_penalty`](../ILeanSafeAutonomyCBF/Feasibility/Positive.lean#L75) |
| 适用限制 | 针对递推行。统一选权不要求所有点使用同一个输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-017"></a>

### PEN-017 · 由单侧损失估计得到显式罚权界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Explicit penalty bound from one-sided loss |
| 来源 | [§4.1 · 严格正罚权的补充条件](Chapter4Coverage.md#positive)，项目推导 |
| 数学假设 | 每点同一输入在零权时裕度至少 δ，任意 0 < r ≤ η 时损失至多 rC，C > 0。 |
| 数学结论 | 共同权重满足 0 < ε ≤ min(η, δ/C) 时整个指定域上递推行可行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.penalty_feasible_of_error_bound`](../ILeanSafeAutonomyCBF/Feasibility/Positive.lean#L96) |
| 适用限制 | 允许非紧域。必须有统一损失控制，未保证高阶初值成员关系。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-018"></a>

### PEN-018 · 二阶线性增益的初值判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Order-two initial region for linear gains |
| 来源 | [§4.1 · 二阶线性增益的修正条件](Chapter4Coverage.md#second)，项目推导 |
| 数学假设 | 自主输出，两级增益均由恒等函数加权。 |
| 数学结论 | 初值属于交集当且仅当 b ≥ 0 且 Lf b + p₁ b ≥ 0。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_linear_penalty_region_iff`](../ILeanSafeAutonomyCBF/Feasibility/SecondOrder.lean#L29) |
| 适用限制 | 第二权重不影响该交集。式中使用原书下标。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-019"></a>

### PEN-019 · 二阶递推行与展开行的精确修正项

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact second-order penalty correction |
| 来源 | [§4.1 · 二阶线性增益的修正条件](Chapter4Coverage.md#second)，项目推导 |
| 数学假设 | 区域相对阶为二，取域内点与加权恒等增益。 |
| 数学结论 | 两种末行相等，相对于零权行的修正均为 (p₁+p₂)ψ₁ − p₁²b。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.linear_penalty_values`](../ILeanSafeAutonomyCBF/Feasibility/SecondOrder.lean#L43) |
| 适用限制 | 在 ψ₁ = 0 处增大第二权重不能弥补损失。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pen-020"></a>

### PEN-020 · 二阶有界输出与裕度充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Order-two feasibility from an output cap |
| 来源 | [§4.1 · 二阶线性增益的修正条件](Chapter4Coverage.md#second)，项目推导 |
| 数学假设 | 二阶相对阶，b ≤ B，零权行逐点有裕度至少 δ 的合法输入，两权非负且 p₁²B ≤ δ。 |
| 数学结论 | 整个指定域与加权交集相交处存在同时满足两种末行的合法输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.compatible_linear_penalty_of_margin`](../ILeanSafeAutonomyCBF/Feasibility/SecondOrder.lean#L71) |
| 适用限制 | 不要求速度有界。一般系统仅有充分性，双积分器的精确阈值见[反例 59](Assumptions.md#penalty-59)。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 4.2 节引言与第 4.2.1 节 · 一阶可行性保证

<a id="con-024"></a>

### CON-024 · 逐状态无冲突的共同输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common inputs at each state |
| 来源 | [§4.2.1 · 定义 4.2](Chapter4Coverage.md#slab) |
| 数学假设 | 给定状态域 X、各状态的允许输入域 D(x) 和约束族 Cᵢ(x)。 |
| 数学结论 | 无冲突当且仅当每个 x ∈ X 都存在同一个 u ∈ D(x) 满足所有 u ∈ Cᵢ(x)。 |
| Lean 声明 | [`SafeAutonomyCBF.isConflictFreeOn_iff`](../ILeanSafeAutonomyCBF/Constraints/ConflictFree.lean#L31) |
| 适用限制 | 输入可随状态变化。结论不保证能选出连续反馈，见[逐状态示例](../Tests/ConflictFree.lean#L19)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-025"></a>

### CON-025 · 非负系数下的最小化顶点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower corner for nonnegative coefficients |
| 来源 | [§4.2.1 · 式 (4.9)](Chapter4Coverage.md#slab) |
| 数学假设 | 有限维欧氏空间，线性行 a 的每个坐标系数均非负。 |
| 数学结论 | 按系数符号构造的最小化顶点恰为下界向量 l。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.minCorner_of_nonneg`](../ILeanSafeAutonomyCBF/Constraints/ConflictFree.lean#L47) |
| 适用限制 | 零系数也选下界。顶点属于原盒还须 l ≤ h，见 [CON-021](#con-021)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-026"></a>

### CON-026 · 非负系数下的投影区间约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Slab for nonnegative coefficients |
| 来源 | [§4.2.1 · 式 (4.10)](Chapter4Coverage.md#slab) |
| 数学假设 | 有限维欧氏空间，线性行 a 的各分量非负。 |
| 数学结论 | 按符号选择两端顶点得到的放宽集等于满足 a(l) ≤ a(u) ≤ a(h) 的输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.boxSlab_of_nonneg`](../ILeanSafeAutonomyCBF/Constraints/ConflictFree.lean#L54) |
| 适用限制 | 这里只限制线性投影。当 a = 0 时放宽集是整个输入空间。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-027"></a>

### CON-027 · 输入盒包含于单行投影的放宽集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Box inclusion in the projected slab |
| 来源 | [§4.2.1 · 式 (4.9)–(4.10) 的任意符号推广](Chapter4Coverage.md#slab) |
| 数学假设 | 有限维欧氏输入盒，线性行系数的符号任意。 |
| 数学结论 | 每个盒内输入的线性投影均位于按系数符号选择的两个顶点的投影之间。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.euclidean_subset_boxSlab`](../ILeanSafeAutonomyCBF/Constraints/ConflictFree.lean#L60) |
| 适用限制 | 原盒为空时包含关系仍成立。反向包含一般不成立，见[越界输入](../Tests/ConflictFree.lean#L38)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-028"></a>

### CON-028 · 投影放宽与原输入盒的单行可行性等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Single-row feasibility under slab relaxation |
| 来源 | [§4.2.1 · 引理 4.1 的双向版本](Chapter4Coverage.md#slab) |
| 数学假设 | 有限维欧氏输入盒满足 l ≤ h，按同一仿射行的线性部分构造放宽集。 |
| 数学结论 | 该行与放宽集有公共输入当且仅当它与原盒有公共输入。由放宽集返回原盒时可选最小化顶点。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.boxSlab_feasible_iff`](../ILeanSafeAutonomyCBF/Constraints/ConflictFree.lean#L88) |
| 适用限制 | 保留的是单行可行性。放宽后的具体输入可能越界，换到顶点时其他硬约束须重新核对。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-029"></a>

### CON-029 · 含零区间的最大对称内区间

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Largest centered subinterval |
| 来源 | [§4.2.1 · 式 (4.19)–(4.20)](Chapter4Coverage.md#sign) |
| 数学假设 | 标量上下界满足 l ≤ 0 ≤ h。 |
| 数学结论 | 半径 r = min(−l, h) 非负，区间 [−r,r] 包含于 [l,h]，任何以零为中心的内区间半径均不超过 r。 |
| Lean 声明 | [`SafeAutonomyCBF.InputBox.symmetricRadius_spec`](../ILeanSafeAutonomyCBF/Constraints/SymmetricBox.lean#L30) |
| 适用限制 | 一端为零时只保留零输入。原区间不含零时不适用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-030"></a>

### CON-030 · 逐分量对称化后的输入盒包含关系

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Inclusion of the inner symmetric box |
| 来源 | [§4.2.1 · 式 (4.19)–(4.20) 的向量形式](Chapter4Coverage.md#sign) |
| 数学假设 | 有限维欧氏输入盒逐坐标含零，分别取 rᵢ = min(−lᵢ, hᵢ)。 |
| 数学结论 | 各坐标限制在 [−rᵢ,rᵢ] 内的输入均属于原盒。 |
| Lean 声明 | [`SafeAutonomyCBF.InputBox.euclidean_symmetric_subset`](../ILeanSafeAutonomyCBF/Constraints/SymmetricBox.lean#L45) |
| 适用限制 | 缩小后的盒可能丢失原可行输入，见[严格包含示例](../Tests/ConflictFree.lean#L62)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-031"></a>

### CON-031 · 任意符号下单个输入分量的投影界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projected bounds for either coefficient sign |
| 来源 | [§4.2.1 · 式 (4.18)、(4.21) 的任意符号推广](Chapter4Coverage.md#sign) |
| 数学假设 | 实系数 a 任意，标量输入 u ∈ [−r,r]。 |
| 数学结论 | 投影 −au 落在以零为中心、半径为 $\lvert a\rvert r$ 的闭区间内。 |
| Lean 声明 | [`SafeAutonomyCBF.InputBox.neg_mul_mem_symmetric`](../ILeanSafeAutonomyCBF/Constraints/SymmetricBox.lean#L53) |
| 适用限制 | 系数为零时投影恒为零。对状态变化的系数只给逐点界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-032"></a>

### CON-032 · 非正系数下内区间的投影包含关系

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projected interval inclusion for a nonpositive coefficient |
| 来源 | [§4.2.1 · 式 (4.18)–(4.21)](Chapter4Coverage.md#sign) |
| 数学假设 | l ≤ 0 ≤ h，a ≤ 0，取 r = min(−l, h)。 |
| 数学结论 | 内区间的投影 [ar,−ar] 包含于原投影 [−al,−ah]。 |
| Lean 声明 | [`SafeAutonomyCBF.InputBox.symmetric_projection_subset`](../ILeanSafeAutonomyCBF/Constraints/SymmetricBox.lean#L61) |
| 适用限制 | a = 0 时两区间都退化为单点。正系数下须调换投影端点的次序。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-033"></a>

### CON-033 · 对称盒上的精确最大裕度

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact affine margin on a symmetric box |
| 来源 | [§4.2.1 · 式 (4.18)–(4.21) 的裕度推论](Chapter4Coverage.md#sign) |
| 数学假设 | 有限维欧氏输入盒 [−r,r] 逐分量半径非负，仿射行为 a(u) ≤ d。 |
| 数学结论 | 最大裕度恰为 $d+\sum_i\lvert a_i\rvert r_i$，其中 $a_i$ 是线性部分在第 i 个标准基向量上的值。 |
| Lean 声明 | [`SafeAutonomyCBF.AffineConstraint.margin_symmetric`](../ILeanSafeAutonomyCBF/Constraints/SymmetricBox.lean#L75) |
| 适用限制 | 等式逐状态成立。系数变号时裕度可能不可微，见[反例 63](Assumptions.md#symmetric-63)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-001"></a>

### FEAS-001 · 由保持性和后继存在性推出一步可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One-step feasibility from a preserved level |
| 来源 | [§4.2 · 定义 4.1](Chapter4Coverage.md#successor) |
| 数学假设 | 域内非负水平蕴含原问题可行。合格状态至少有一个后继，每个允许后继均保持域和非负水平。 |
| 数学结论 | 规定转移关系下，当前可行且水平非负时，每个允许后继均可行。 |
| Lean 声明 | [`SafeAutonomyCBF.isFeasibilityConstraintOn_of_preserved`](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean#L30) |
| 适用限制 | 须指定允许的控制选择与后继，不能用空转移关系充当证明。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-002"></a>

### FEAS-002 · 允许转移链上的逐步可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility along permitted transitions |
| 来源 | [§4.2 · 定义 4.1 的迭代](Chapter4Coverage.md#successor) |
| 数学假设 | 一步可行性成立，转移保持域和非负水平，给定符合关系的状态序列与合格初值。 |
| 数学结论 | 每个自然数下标的状态均在域内、原问题可行且水平非负。 |
| Lean 声明 | [`SafeAutonomyCBF.IsFeasibilityConstraintOn.along`](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean#L41) |
| 适用限制 | 没有从一步定义推断增广问题自动可行，也不涉及采样时刻发散。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-003"></a>

### FEAS-003 · 有证书的保持段终点仍满足水平约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Endpoint of a certified hold |
| 来源 | [§4.2 · 定义 4.1 的保持段条件](Chapter4Coverage.md#successor) |
| 数学假设 | 合法常值输入的正时长解在域内，整段满足辅助行，初始水平非负，水平函数连续可微，辅助增益在负半轴非正。 |
| 数学结论 | 终点仍在域内且水平非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasCertifiedHold.endpoint`](../ILeanSafeAutonomyCBF/Feasibility/Recursive.lean#L67) |
| 适用限制 | 仅在采样点验证辅助行不足以应用此结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-004"></a>

### FEAS-004 · 原 CBF 行在输入盒与投影条带上的等价可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equivalent feasibility of a CBF row on a box and its slab |
| 来源 | [§4.2.1 · 引理 4.1](Chapter4Coverage.md#slab) |
| 数学假设 | 有限维欧氏输入，输入集恰为逐分量下界不超过上界的盒。 |
| 数学结论 | 给定状态时，合法安全输入存在当且仅当 CBF 半空间与投影条带相交。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.safeInputs_nonempty_iff_slab`](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean#L32) |
| 适用限制 | 针对单行。不能把条带中的任意见证直接作为执行输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-005"></a>

### FEAS-005 · 非正控制系数下的统一最优顶点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A common maximizing corner for nonpositive coefficients |
| 来源 | [§4.2.1 · 式 (4.9)–(4.12)](Chapter4Coverage.md#barrier) |
| 数学假设 | 欧氏输入盒非空，在域内每个标准基方向的控制 Lie 导数非正。 |
| 数学结论 | 整个状态域都可选输入下界向量最大化控制项。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.isFeasibilityCorner_of_nonpos`](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean#L42) |
| 适用限制 | 系数变号时须另证统一顶点或采用逐点支持值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-006"></a>

### FEAS-006 · 可行性障碍的精确水平判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact feasibility test at an extremizing input |
| 来源 | [§4.2.1 · 式 (4.11)–(4.12)](Chapter4Coverage.md#barrier) |
| 数学假设 | 同一合法输入在域内处处最大化原行控制项，当前状态在域内。 |
| 数学结论 | 存在满足原行及输入界的输入当且仅当可行性障碍值非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsFeasibilityCorner.feasible_iff`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L53) |
| 适用限制 | 这是单个状态的判据，不保证沿解保持。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-007"></a>

### FEAS-007 · 由原行和非负残差推出辅助行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | The original row and nonnegative residual imply the auxiliary row |
| 来源 | [§4.2.1 · 式 (4.14)–(4.15)](Chapter4Coverage.md#candidate) |
| 数学假设 | 同一状态和输入下，原行与精确残差都非负。 |
| 数学结论 | 可行性障碍对应的 CBF 行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.cbfValue_feasibilityBarrier_nonneg`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L61) |
| 适用限制 | 输入界须另行验证，两个不同输入的见证不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-008"></a>

### FEAS-008 · 残差直接依赖输入的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Criterion for direct control dependence |
| 来源 | [§4.2.1 · 定义 4.3](Chapter4Coverage.md#candidate) |
| 数学假设 | 固定状态、原行、顶点及两级增益。 |
| 数学结论 | 存在两个输入使残差不同，当且仅当可行性障碍与原障碍的控制线性映射不相等。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.feasibilityResidual_direct_iff`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L68) |
| 适用限制 | 输入在环境空间中取值。此处只判断代数依赖，沿解解释见 [FEAS-060](#feas-060)。映射相等后仍须独立验证状态函数的一阶相对阶。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-009"></a>

### FEAS-009 · 一般线性增益下的精确残差展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Residual expansion for an arbitrary linear gain |
| 来源 | [§4.2.1 · 定义 4.3 后的展开](Chapter4Coverage.md#candidate) |
| 数学假设 | 原增益为 k 倍恒等函数，原输出、漂移 Lie 导数和固定输入的控制项在该点可微。 |
| 数学结论 | 展开得到二阶项、固定控制项的导数、(k−1) 倍原输出变化率及 αf(bF)−kb。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.feasibilityResidual_linear`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L87) |
| 适用限制 | 原书简式在单位斜率下成立，一般斜率有额外项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-010"></a>

### FEAS-010 · 沿解保持原安全输入集非空

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of nonempty safe inputs along a solution |
| 来源 | [§4.2.1 · 定理 4.2](Chapter4Coverage.md#barrier) |
| 数学假设 | 存在统一顶点，闭区间解留域，初始原行可行，bF 连续可微，辅助增益在负半轴非正，实际控制整段满足辅助行。 |
| 数学结论 | 整段每个状态都有满足输入界及原行的输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.safeInputs_nonempty_on_of_feasibilityBarrier`](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean#L67) |
| 适用限制 | 结论中的输入可以不同于当前控制，未证明实际控制满足原行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-011"></a>

### FEAS-011 · 原行与直接残差保持可行性水平

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preserving the feasibility level via a direct residual |
| 来源 | [§4.2.1 · 式 (4.15)](Chapter4Coverage.md#candidate) |
| 数学假设 | 统一顶点、域内闭区间解、初始原行可行、bF 连续可微和负半轴增益符号成立。实际控制整段满足原行及残差行。 |
| 数学结论 | 整段可行性障碍值非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.feasible_on_of_residual`](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean#L84) |
| 适用限制 | 不从原行与残差行分别可行推出二者有共同输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-012"></a>

### FEAS-012 · 正比例控制行的共同输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A common input for positively proportional rows |
| 来源 | [§4.2.1 · 定理 4.3 的几何步骤](Chapter4Coverage.md#candidate) |
| 数学假设 | 第一行有合法输入，零是第二行的合法输入，第二个控制线性映射是第一个的严格正倍数。 |
| 数学结论 | 存在同时满足两行的合法输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.safeInputs_inter_of_parallel`](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean#L32) |
| 适用限制 | 共同见证可以依赖状态，未证明所有满足第二行的输入都满足第一行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-013"></a>

### FEAS-013 · 由状态残差证书取得候选性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A certified state residual is a candidate |
| 来源 | [§4.2.1 · 定义 4.3](Chapter4Coverage.md#candidate) |
| 数学假设 | 满足状态型候选条件，特别是残差恒等式和一阶相对阶。 |
| 数学结论 | 将状态函数视为忽略控制参数的函数后满足候选定义。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.CandidateConditions.candidate`](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean#L60) |
| 适用限制 | 该结构还携带定理 4.3 的条件，候选性本身不要求这些附加条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-014"></a>

### FEAS-014 · 两级非负水平下三行有共同输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One admissible input satisfies all three rows |
| 来源 | [§4.2.1 · 定理 4.3](Chapter4Coverage.md#candidate) |
| 数学假设 | 状态型候选条件、固定顶点、当前状态在域内，bF 与候选值均非负，候选增益在非负半轴为 K 类。 |
| 数学结论 | 同一个合法输入满足原行、候选行与可行性障碍行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.CandidateConditions.common_input`](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean#L70) |
| 适用限制 | 需要两个水平条件，结论是逐点存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-015"></a>

### FEAS-015 · 沿共同控制保持两个非负水平

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Both levels persist under joint enforcement |
| 来源 | [§4.2.1 · 定理 4.3](Chapter4Coverage.md#candidate) |
| 数学假设 | 域内解，状态型候选条件及统一顶点，初始原行可行且候选值非负。两输出连续可微，两增益在负半轴非正。控制全程满足输入界、原行和候选行。 |
| 数学结论 | 沿该解候选值及可行性障碍值保持非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.CandidateConditions.preserve`](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean#L89) |
| 适用限制 | 须验证实际共同控制，单独执行候选行会失败。余量可直接由原行成员关系推出。只知道行值时见 [FEAS-103](#feas-103)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-016"></a>

### FEAS-016 · 固定顶点控制同时实现三行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Constructive simultaneous enforcement at a fixed corner |
| 来源 | [§4.2.1 · 定理 4.3 的构造性修正](Chapter4Coverage.md#candidate) |
| 数学假设 | 状态型候选条件及统一顶点，该常值控制的解存在且留域，两个初值非负，bF 域内可微，辅助增益在负半轴非正，候选增益在非负半轴为 K 类。 |
| 数学结论 | 沿解候选值非负，顶点本身全程合法且满足原行、候选行和可行性障碍行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.CandidateConditions.corner_solution`](../ILeanSafeAutonomyCBF/Feasibility/Candidate.lean#L126) |
| 适用限制 | 证明特定控制器可行。对任意候选行控制器及轨迹全局存在性没有承诺。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-017"></a>

### FEAS-017 · 直接残差行的成员判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Membership in the direct residual row |
| 来源 | [§4.2.1 · 式 (4.15)](Chapter4Coverage.md#augmented) |
| 数学假设 | 给定原 CBF 数据、固定输入、辅助增益和当前状态。 |
| 数学结论 | 输入属于残差仿射行当且仅当式 (4.14) 的精确残差非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_residualRow_iff`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L36) |
| 适用限制 | 行本身不含物理输入界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-018"></a>

### FEAS-018 · 增广点问题可行的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of an augmented point problem |
| 来源 | [§4.2.1 · 式 (4.17) 的逐点约束](Chapter4Coverage.md#augmented) |
| 数学假设 | 给定点问题和一条额外硬行，CLF 松弛量可自由取实数。 |
| 数学结论 | 增广问题可行当且仅当原安全输入集与额外硬行有公共元素。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwiseWithRow_isFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L58) |
| 适用限制 | 不要求目标取到最小值，不能从逐点存在性推得整段控制。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-019"></a>

### FEAS-019 · 增广轨迹问题的松弛消去

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Slack elimination on an augmented trajectory |
| 来源 | [§4.2.1 · 式 (4.17)](Chapter4Coverage.md#augmented) |
| 数学假设 | 固定状态轨迹、输入轨迹和附加仿射行。 |
| 数学结论 | 存在可行松弛函数当且仅当轨迹符合原动力学、初值和输入界且全程执行共同硬约束。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.exists_slack_withRow_iff`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L75) |
| 适用限制 | 仅消去自由松弛，不涉及代价可积性或最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-020"></a>

### FEAS-020 · 由保持段证书推出下一次 QP 可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Successor QP feasibility from certified holds |
| 来源 | [§4.2 · 定义 4.1 与式 (4.13)](Chapter4Coverage.md#successor) |
| 数学假设 | 统一顶点、连续可微的可行性障碍和负半轴非正增益。域内每个可行状态至少有一个允许后继，所有允许转移均有整段证书。 |
| 数学结论 | 可行性障碍在该转移关系下满足定义 4.1。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.isFeasibilityConstraintOn_of_holds`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L89) |
| 适用限制 | 结论针对原点问题。用优化器定义转移时，须检查其实际保持段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-021"></a>

### FEAS-021 · 沿解保证增广点问题可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Augmented pointwise feasibility along a solution |
| 来源 | [§4.2.1 · 定理 4.2 的增广逐点版本](Chapter4Coverage.md#barrier) |
| 数学假设 | 统一顶点、域内解、初始点问题可行、bF 连续可微、负半轴增益符号和实际辅助行成立。域内原行可行时可兼容附加行。 |
| 数学结论 | 每一时刻的增广点问题有可行决策。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.pointwiseWithRow_on_of_feasibilityBarrier`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L105) |
| 适用限制 | 用于原书时附加行取式 (4.13)。兼容性须对同一输入验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-022"></a>

### FEAS-022 · 共同反馈给出有限时域可行轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-horizon feasibility from common feedback |
| 来源 | [§4.2.1 · 定理 4.2 的轨迹版本](Chapter4Coverage.md#barrier) |
| 数学假设 | 辅助障碍有 CBF 证书且初值在其安全集内，局部 Lipschitz 反馈在该集合同时满足两行及输入界，闭环前向完备。 |
| 数学结论 | 存在满足式 (2.20) 的状态、输入和松弛轨迹。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.isFeasible_of_common_feedback`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L123) |
| 适用限制 | 反馈和解的存在条件须独立核查，不声称取得最优值。参阅[下游调用](../integration/Downstream/IntegralDemo/Feasibility.lean#L232)与[反例 70](Assumptions.md#candidate-escape-70)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-023"></a>

### FEAS-023 · 状态候选给出增广问题的可行控制

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A state candidate realizes the augmented trajectory constraints |
| 来源 | [§4.2.1 · 定理 4.3 与式 (4.17)](Chapter4Coverage.md#augmented) |
| 数学假设 | 满足固定顶点构造的候选、可微性、增益及两个初值条件，给定从指定初值出发且全程留域的顶点控制解。 |
| 数学结论 | 存在松弛轨迹，使该解和常值输入同时满足式 (2.20) 与式 (4.16)。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.exists_slack_of_candidate`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L139) |
| 适用限制 | 只证明该控制可行，不推出其最优性或任意候选控制均可行。参阅[顶点解正例](../integration/Downstream/IntegralDemo/Feasibility.lean#L237)及[缺少留域解时的检验](../Tests/Counterexamples/CandidateEscape.lean#L145)。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 4.2.2 节 · 高相对阶约束的可行性保证

<a id="feas-024"></a>

### FEAS-024 · 自治 HOCBF 末行化为一阶 CBF 行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | The autonomous HOCBF row as a first-order CBF row |
| 来源 | [§4.2.2 · 式 (4.22) 的递推形式](Chapter4Coverage.md#high-rows) |
| 数学假设 | 给定自治输出 b、逐层增益、正阶 m = n + 1、时刻、状态与输入。 |
| 数学结论 | 递推末行的值等于以 ψₙ 为障碍、以零基编号的 α n 为增益的一阶 CBF 行值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfValue_eq_cbfValue_last`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L30) |
| 适用限制 | 此为递推表达式恒等式。识别原书展开式还要核查可微性与控制系数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-025"></a>

### FEAS-025 · 自治 HOCBF 与末级一阶约束的输入集相等

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality of HOCBF and last-level admissible input sets |
| 来源 | [§4.2.2 · 式 (4.22) 的输入集](Chapter4Coverage.md#high-rows) |
| 数学假设 | 给定正阶自治 HOCBF 的递推数据、物理输入集和时空点。 |
| 数学结论 | 满足输入界及高阶末行的输入集，恰为 ψₙ 与末级增益给出的一阶安全输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfInputs_eq_safeInputs_last`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L41) |
| 适用限制 | 两集合可以同时为空，等式本身不保证可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-026"></a>

### FEAS-026 · 递推链确定末级控制系数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | The HOCBF chain identifies the last control coefficient |
| 来源 | [§4.2.2 · 式 (4.22) 的控制系数](Chapter4Coverage.md#high-rows) |
| 数学假设 | 自治输出 b 具有 m = n + 1 阶 HOCBF 结构链。 |
| 数学结论 | 每个状态下，ψₙ 的控制 Lie 导数等于 b 的 n 次漂移 Lie 导数的控制 Lie 导数。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasHOCBFChain.lieG_last`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L51) |
| 适用限制 | 无需全域可行性。该系数对应 ψₙ，可行性障碍的控制系数须另算。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-027"></a>

### FEAS-027 · 高阶可行性障碍与原书展开式一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | The high-order feasibility level equals the expanded autonomous row |
| 来源 | [§4.2.2 · 式 (4.22) 与式 (4.24)](Chapter4Coverage.md#high-rows) |
| 数学假设 | 当 j ≤ n 时 b 的 j 次漂移 Lie 导数可微。当 i + j < n 时 (α i) ∘ ψᵢ 的 j 次漂移 Lie 导数可微。当前状态下 ψₙ 与 b 的 n 次漂移 Lie 导数具有相同控制系数。 |
| 数学结论 | 在任一固定输入处，高阶可行性障碍值等于式 (4.22) 的自治展开行值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highFeasibilityBarrier_eq_autonomousValue`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L65) |
| 适用限制 | 作为式 (4.24) 的最大可行裕量使用时，须另证所选输入合法且最大化该行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-028"></a>

### FEAS-028 · 高阶末行可行的精确符号判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | An exact sign test for HOCBF feasibility |
| 来源 | [§4.2.2 · 式 (4.24)](Chapter4Coverage.md#high-rows) |
| 数学假设 | 自治系统有统一合法输入在域 X 上最大化 ψₙ 的控制项，当前状态属于 X。 |
| 数学结论 | 任意时刻，带输入界的高阶末行可行当且仅当该统一输入给出的可行性障碍值非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsFeasibilityCorner.high_iff`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L80) |
| 适用限制 | 判据针对单行。加入其他硬约束时仍须检查共同输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-029"></a>

### FEAS-029 · 高阶末行在输入盒与带状区域上的可行性等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equivalent box and slab feasibility for a HOCBF row |
| 来源 | [§4.2.2 · 式 (4.23) 与引理 4.1](Chapter4Coverage.md#high-rows) |
| 数学假设 | 输入集为有限维欧氏盒，逐分量下界不超过上界，给定正阶自治 HOCBF 末行。 |
| 数学结论 | 盒内存在满足末行的输入当且仅当末行的半空间与其控制项极值限定的带状区域相交。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfInputs_nonempty_iff_slab`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L93) |
| 适用限制 | 只保持单行可行性。带状区域中的具体输入仍可能越过物理边界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-030"></a>

### FEAS-030 · 非正高阶控制系数给出统一最优下界顶点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A maximizing lower corner for nonpositive high-order coefficients |
| 来源 | [§4.2.2 · 式 (4.22)–(4.24) 的符号条件](Chapter4Coverage.md#high-rows) |
| 数学假设 | 欧氏输入盒非空，自治 HOCBF 结构链成立，域 X 内 b 的 n 次漂移 Lie 导数沿各标准控制方向的导数均非正。 |
| 数学结论 | 输入下界向量在整个 X 上最大化递推末行的控制项。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highCorner_of_nonpos`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L103) |
| 适用限制 | 顶点达到最大值仍可能得到负值，可行性须另核查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-031"></a>

### FEAS-031 · 高阶末行与精确残差还原辅助行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recovering the auxiliary row from the HOCBF row and residual |
| 来源 | [§4.2.2 · 式 (4.25)–(4.26)](Chapter4Coverage.md#high-control) |
| 数学假设 | 给定正阶自治递推数据、定义可行性障碍的固定输入、辅助增益以及当前时空点与实际输入。 |
| 数学结论 | 同一实际输入下，原高阶末行值加上式 (4.26) 的精确残差等于式 (4.25) 的辅助行值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfValue_add_highResidual`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L120) |
| 适用限制 | 残差可直接依赖输入。两项分别存在非负取值不能代替同一输入的验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-032"></a>

### FEAS-032 · 高阶残差与输入无关的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Input independence of the high-order residual |
| 来源 | [§4.2.2 · 式 (4.26) 与控制系数](Chapter4Coverage.md#high-degree) |
| 数学假设 | 固定当前状态、高阶递推数据、定义可行性障碍的输入及辅助增益。 |
| 数学结论 | 高阶残差对任意两输入取值相同，当且仅当可行性障碍与 ψₙ 的控制 Lie 导数相等。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highResidual_independent_iff`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L130) |
| 适用限制 | 量词遍历整个输入向量空间。只在退化的物理输入集上检验可能遗漏输入依赖。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-033"></a>

### FEAS-033 · 纯状态残差保证高阶可行性障碍具有一阶相对阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A state-only residual guarantees relative degree one |
| 来源 | [§4.2.2 · 式 (4.24) 后相对阶断言的充分条件](Chapter4Coverage.md#high-degree) |
| 数学假设 | 自治 HOCBF 结构链成立，域 X 非空，可行性障碍在 X 各点可微，域内每一点的残差在整个输入空间上均与输入无关。 |
| 数学结论 | 高阶可行性障碍在 X 上具有一阶相对阶。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highBarrier_degree_one_of_independent`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L140) |
| 适用限制 | 这是充分条件。仅凭原障碍的相对阶不能排除导数抵消。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-034"></a>

### FEAS-034 · 线性末级增益下可行性障碍相对阶为一的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact relative-degree-one test for a linear final gain |
| 来源 | [§4.2.2 · 式 (4.24) 后相对阶断言的线性增益修正](Chapter4Coverage.md#high-degree) |
| 数学假设 | 自治 HOCBF 结构链成立，域 X 非空，末级增益为 s ↦ k s。令 w = ψₙ，d = L_f w + L_g w · u₀，其中 u₀ 固定，w 和 d 在 X 各点可微。 |
| 数学结论 | 可行性障碍在 X 上具有一阶相对阶，当且仅当每个域内点均有 L_g d + k L_g L_fⁿ b ≠ 0。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highBarrier_degree_one_iff_linear`](../ILeanSafeAutonomyCBF/Feasibility/HighOrder.lean#L154) |
| 适用限制 | 必须核查两项之和。即使第二项非零，第一项仍可能与之完全抵消。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-035"></a>

### FEAS-035 · 辅助行保持高阶安全输入集非空

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preserving HOCBF feasibility along a solution |
| 来源 | [§4.2.2 · 定理 4.4 的沿解可行性](Chapter4Coverage.md#high-control) |
| 数学假设 | 存在统一最优顶点，闭区间解留域，初始高阶末行可行，可行性障碍连续可微，辅助增益在负半轴非正，实际控制全程满足辅助行。 |
| 数学结论 | 沿该解的每一时刻，都存在满足物理输入界与高阶末行的输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfInputs_nonempty_on_of_highBarrier`](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L31) |
| 适用限制 | 逐点存在的输入可以不同于实际控制。输出安全还需验证实际控制和高阶初值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-036"></a>

### FEAS-036 · 原高阶末行与残差共同保持可行性障碍非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preserving the high-order feasibility level via the residual |
| 来源 | [§4.2.2 · 式 (4.26) 的直接残差分支](Chapter4Coverage.md#high-control) |
| 数学假设 | 具备统一最优顶点和域内闭区间解，初始高阶末行可行，可行性障碍连续可微，辅助增益在负半轴非正。实际输入全程合法并同时使原末行值与残差非负。 |
| 数学结论 | 可行性障碍值沿解全程非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highBarrier_on_of_residual`](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L45) |
| 适用限制 | 允许残差直接依赖输入，也无需预设可行性障碍有一阶相对阶。全程合法且通过末行已足以逐点推出余量非负。比较证明可用 [FEAS-101](#feas-101)，只知切换前合法可行时见 [FEAS-099](#feas-099)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-037"></a>

### FEAS-037 · 从高阶首项的平行条件构造状态型候选

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A state candidate from alignment with the leading control coefficient |
| 来源 | [§4.2.2 · 定理 4.5 的候选条件](Chapter4Coverage.md#high-control) |
| 数学假设 | 自治 HOCBF 结构链成立。域内所有输入的精确残差均等于状态函数 φ，φ 具有一阶相对阶且漂移 Lie 导数非负，L_g φ = γ L_g L_fⁿ b，γ 为正常数，零输入合法。 |
| 数学结论 | φ 满足以 ψₙ 为障碍、以末级增益构成的状态型候选条件。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highCandidate_of_parallel`](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L62) |
| 适用限制 | 该构造只核验候选条件，未给出初值非负性或统一最优顶点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-038"></a>

### FEAS-038 · 高阶末行、候选行与辅助行的共同输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A common input for the HOCBF, candidate and auxiliary rows |
| 来源 | [§4.2.2 · 定理 4.5 的逐点结论](Chapter4Coverage.md#high-control) |
| 数学假设 | 满足状态型候选条件，存在统一最优顶点。当前状态在域内，可行性障碍及候选值均非负，候选增益在非负半轴为 K 类。 |
| 数学结论 | 给定时刻存在一个合法输入，同时满足原高阶末行、候选行与可行性障碍行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.CandidateConditions.high_common_input`](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L75) |
| 适用限制 | 逐点存在性不保证任意候选行控制都满足原末行，也未给出闭环解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-039"></a>

### FEAS-039 · 共同控制保持候选值与高阶可行性障碍非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of both levels under a common control |
| 来源 | [§4.2.2 · 定理 4.5 的共同控制修正](Chapter4Coverage.md#high-control) |
| 数学假设 | 满足状态型候选条件，存在统一最优顶点和域内闭区间解。初始末行可行且候选值非负，两函数连续可微，两增益在负半轴非正。实际输入全程合法并满足原高阶末行和候选行。 |
| 数学结论 | 沿解候选值和高阶可行性障碍值均保持非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.CandidateConditions.high_preserve`](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L87) |
| 适用限制 | 适用于实际满足两行的控制器。单独执行候选行不足以引用此定理。余量分量由成员关系直接给出。分开比较两水平见 [FEAS-104](#feas-104)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-040"></a>

### FEAS-040 · 固定顶点控制实现高阶末行、候选行与辅助行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Constructive enforcement of all three rows by a fixed corner |
| 来源 | [§4.2.2 · 定理 4.5 的构造性修正](Chapter4Coverage.md#high-control) |
| 数学假设 | 状态型候选条件成立，统一最优顶点的常值控制解存在且留域，候选与可行性障碍初值均非负。可行性障碍在域内可微，辅助增益在负半轴非正，候选增益在非负半轴为 K 类。 |
| 数学结论 | 沿解候选值保持非负，该顶点全程合法且满足原高阶末行、候选行与可行性障碍行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.CandidateConditions.high_corner_solution`](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L103) |
| 适用限制 | 针对给定顶点的解。无需预设其全程满足原行，也未证明任意反馈的解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-041"></a>

### FEAS-041 · 沿实际执行高阶末行的解保持各级约束及输出安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order region and output safety along an enforced trajectory |
| 来源 | [§4.2.2 · 定理 4.4–4.5 与定理 3.2 的安全性衔接](Chapter4Coverage.md#high-control) |
| 数学假设 | 具有正阶 HOCBF 结构链和闭区间解，初始状态满足全部高阶水平约束，各级增益在负半轴非正，实际输入全程合法且满足原高阶末行。 |
| 数学结论 | 整段解留在各级安全集的交集中，且原输出始终非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasHOCBFChain.region_and_output_on`](../ILeanSafeAutonomyCBF/Feasibility/HighOrderControl.lean#L120) |
| 适用限制 | 允许显含时间的输出。无需全域可行性，但逐点存在其他可行输入不足以证明当前解安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-042"></a>

### FEAS-042 · 高阶轨迹的自由松弛存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Free CLF slack for a high-order trajectory |
| 来源 | [§4.2.2 · 式 (4.27)](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 固定轨迹与物理输入，松弛为任意实值函数。 |
| 数学结论 | 存在松弛使增广轨迹可行，当且仅当满足动力学、初值、输入域，并且同一输入逐时满足高阶末行和所有附加行。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.exists_highSlack_iff`](../ILeanSafeAutonomyCBF/OptimalControl/HighOrder.lean#L43) |
| 适用限制 | 给松弛加上界或要求代价可积时须另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-043"></a>

### FEAS-043 · 一阶空附加族还原原问题

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order reduction to the original OCP-CBF |
| 来源 | [§4.2.2 · 式 (2.20) 与式 (4.27)](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 阶数为一，没有附加行，首级增益等于原 CBF 增益。 |
| 数学结论 | 同一轨迹、控制、松弛下两种可行性等价。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.highFeasible_one_iff`](../ILeanSafeAutonomyCBF/OptimalControl/HighOrder.lean#L57) |
| 适用限制 | 高阶情形使用递推末行，不能额外强加原来的一阶行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-044"></a>

### FEAS-044 · 高阶增广轨迹恢复原问题安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety of a feasible high-order trajectory |
| 来源 | [§4.2.2 · 定理 4.4–4.5 与式 (4.27)](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 增广轨迹可行，具有高阶递推链，初值属于完整交集，各级增益在负半轴非正。 |
| 数学结论 | 原 OCP 可行且全时域保持每一层安全约束。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.HighFeasible.safe`](../ILeanSafeAutonomyCBF/OptimalControl/HighOrder.lean#L72) |
| 适用限制 | 只由末行逐点存在输入不能使用该结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-045"></a>

### FEAS-045 · 直接分支的高阶残差行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact input test for the direct residual row |
| 来源 | [§4.2.2 · 式 (4.26)–(4.27)](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 在末级障碍上使用指定顶点和辅助增益形成残差行。 |
| 数学结论 | 输入满足该仿射行等价于高阶残差非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_highResidualRow_iff`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean#L29) |
| 适用限制 | 还要分别检查输入域及原高阶行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-046"></a>

### FEAS-046 · 共享最大化输入时的多行联合可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint feasibility with a common maximizing input |
| 来源 | [§4.2.2 · 注 4.1](Chapter4Coverage.md#high-family) |
| 数学假设 | 各高阶行在指定域共享一个合法最大化输入，允许不同阶数与空指标族。 |
| 数学结论 | 同一输入满足全部高阶行，当且仅当每个可行性障碍非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.jointlyFeasible_highRows_iff_of_common_corner`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean#L38) |
| 适用限制 | 共享最大化输入是充分结构条件。一般情形须检查交集。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-047"></a>

### FEAS-047 · 高阶点问题的共同硬约束判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common hard constraints in the high-order point problem |
| 来源 | [§4.2.2 · 式 (4.27) 的逐点形式](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 自治问题，自由实值松弛，指定任意时刻和状态。 |
| 数学结论 | 点问题可行等价于一个合法输入同时满足原高阶行和所有附加行。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.highPointwise_isFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean#L71) |
| 适用限制 | 不自动产生解轨迹或反馈选择。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-048"></a>

### FEAS-048 · 高阶点问题的有限二次规划表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite quadratic representation of the high-order point problem |
| 来源 | [§4.2.2 · 式 (4.27) 的逐点形式](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 实有限维内积输入空间，有限盒约束及附加行，平方范数和非负二次松弛权。 |
| 数学结论 | 把高阶点问题表示为有限仿射约束下的二次规划。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.highPointwise_isQP`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean#L80) |
| 适用限制 | 不含求解器或最优解存在性结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-049"></a>

### FEAS-049 · 从高阶可行轨迹提取逐点决策

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Point decisions along a high-order feasible trajectory |
| 来源 | [§4.2.2 · 式 (4.27)](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 给定增广可行轨迹和时域内时刻。 |
| 数学结论 | 此时实际控制和松弛是对应点问题的可行决策。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.HighFeasible.pointwise`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean#L91) |
| 适用限制 | 未断言逐点最优或逆向可拼接。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-050"></a>

### FEAS-050 · 辅助行保持增广高阶点问题可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Augmented point feasibility under the high-order auxiliary row |
| 来源 | [§4.2.2 · 定理 4.4 的逐点修正](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 初始高阶行可行，给定留域闭环解、最大化顶点、光滑辅助障碍与增益符号条件。解上执行辅助行且非负域内各行相容。 |
| 数学结论 | 沿解每一时刻的增广点问题均可行。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.highPointwise_on_of_highBarrier`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean#L101) |
| 适用限制 | 可行见证与实际控制可能不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-051"></a>

### FEAS-051 · 高阶点问题在认证保持段后的递归可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive high-order point feasibility under certified holds |
| 来源 | [§4.2.2 · 定义 4.1 与定理 4.4](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 顶点、光滑性、增益符号和相容性成立。可行状态有后继，每个允许转移均有满足辅助行的正时长保持段。 |
| 数学结论 | 当前可行及障碍非负保证存在后继且全部允许后继仍可行。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.highPointwise_successor_of_holds`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean#L121) |
| 适用限制 | 单次采样处满足约束不提供整段证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-052"></a>

### FEAS-052 · 共同反馈实现高阶增广可行轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order feasible trajectory from a common feedback |
| 来源 | [§4.2.2 · 定理 4.4 的轨迹修正](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 有辅助 CBF 证书和非负初值。局部 Lipschitz 反馈的闭环前向完备，在辅助安全集上执行全部硬行及辅助行。 |
| 数学结论 | 存在满足初值、动力学、输入域、高阶行、全部附加行和松弛 CLF 的有限时域轨迹。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.exists_highFeasible_of_common_feedback`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean#L142) |
| 适用限制 | 辅助集可独立选取。未从点态非空推导反馈正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-053"></a>

### FEAS-053 · 固定顶点实现状态候选分支的高阶轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Constructive high-order trajectory for the state candidate branch |
| 来源 | [§4.2.2 · 定理 4.5 与式 (4.27)](Chapter4Coverage.md#high-ocp) |
| 数学假设 | 状态候选满足精确残差、相对阶、漂移、正比例及零输入条件。给定最大化顶点的留域解、两项初值、辅助障碍可微性及增益条件。 |
| 数学结论 | 固定该控制即可构造自由松弛，使高阶末行和候选行在整段轨迹上共同成立。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.exists_highSlack_of_candidate`](../ILeanSafeAutonomyCBF/Synthesis/HighOrderFeasibility.lean#L158) |
| 适用限制 | 结论针对构造的控制。任意候选控制的推广见反例 65。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 4.2.2 节例 4.4 · 保守辅助障碍与共同控制

<a id="feas-054"></a>

### FEAS-054 · 缩放下界保证沿解的高阶末行可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Along-solution feasibility from a scaled lower bound |
| 来源 | [§4.2.2 · 定理 4.4 与式 (4.29)–(4.31)](Chapter4Coverage.md#acc-comparison) |
| 数学假设 | 给定留域闭环解及统一最大化输入，精确裕度在域内不小于非负常数乘以辅助水平 L。L 连续可微且初值非负，辅助增益在负半轴非正，实际控制全程满足该辅助行。 |
| 数学结论 | 每个时刻原高阶行都有合法输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfInputs_nonempty_on_of_lower_bound`](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L29) |
| 适用限制 | 只保证输入集非空。初始精确裕度非负一般不能推出 L 初值非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-055"></a>

### FEAS-055 · 从精确裕度和候选值选取共同控制

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A common maximizing control under a conservative comparison |
| 来源 | [§4.2.2 · 式 (4.33)–(4.35)](Chapter4Coverage.md#acc-comparison) |
| 数学假设 | 满足高阶比较条件，指定域内点的精确裕度与候选值非负，候选增益在非负半轴为 K 类。 |
| 数学结论 | 同一个最大化输入满足原高阶行、候选行、归一化辅助行和输入界。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HighFeasibilityComparison.corner_mem`](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L60) |
| 适用限制 | 这是逐点结论，不要求保守水平本身非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-056"></a>

### FEAS-056 · 候选值非负时三行联合可行的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact joint feasibility under a nonnegative candidate |
| 来源 | [§4.2.2 · 例 4.4 中速度上界的充分性](Chapter4Coverage.md#acc-comparison) |
| 数学假设 | 具有高阶比较条件，在域内给定候选值非负的状态及非负半轴上的 K 类候选增益。 |
| 数学结论 | 存在同时满足高阶行、候选行和辅助行的合法输入，当且仅当精确裕度非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HighFeasibilityComparison.common_iff`](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L74) |
| 适用限制 | 速度条件只提供候选非负性，精确裕度须独立核查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-057"></a>

### FEAS-057 · 实际共同控制保持候选与保守水平

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of both levels under joint execution |
| 来源 | [§4.2.2 · 式 (4.33)–(4.35) 的沿解修正](Chapter4Coverage.md#acc-comparison) |
| 数学假设 | 高阶比较条件成立，解留域，候选与辅助水平连续可微且初值非负，候选增益在负半轴非正。实际合法输入全程同时执行原高阶行与候选行。 |
| 数学结论 | 候选与保守水平沿解非负，实际输入也执行归一化辅助行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HighFeasibilityComparison.preserve`](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L85) |
| 适用限制 | 只执行候选行不足以得出结论。原输出安全还须验证高阶初值与比较条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-058"></a>

### FEAS-058 · 固定最大化输入构造三行共同可行轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A corner trajectory satisfying all three rows |
| 来源 | [§4.2.2 · 定理 4.5 的保守辅助障碍版本](Chapter4Coverage.md#acc-comparison) |
| 数学假设 | 具有高阶比较条件和最大化输入的留域解，候选与辅助水平在域内逐点可微且初值非负，候选增益在非负半轴为 K 类。 |
| 数学结论 | 两个水平保持非负，固定控制全程同时满足输入界、高阶行、候选行与辅助行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HighFeasibilityComparison.corner_solution`](../ILeanSafeAutonomyCBF/Feasibility/Comparison.lean#L104) |
| 适用限制 | 该定理使用给定解。例 4.4 另证局部解存在，未据此声称任意指定时域可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 4.3 节 · 区间上的松弛跟踪二次规划

<a id="acc-units-guide"></a>

第 4 章 [ACC 输入换算](Chapter4Coverage.md#acc-units)的 [`input_iff_forcePerMass`](../Examples/ACCUnits.lean#L38)、[`input_iff_forceRatio`](../Examples/ACCUnits.lean#L50) 和 [`input_iff_acceleration`](../Examples/ACCUnits.lean#L88) 可由 `Examples.ACCUnits` 导入。[调用示例](LibraryUsage.md#acc-units)与[误判反例](Assumptions.md#acc-unit-checks)按案例检索，不占用主库定理编号。

<a id="opt-016"></a>

### OPT-016 · 有限仿射约束下二次规划的可行集凸性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convexity of the feasible set of a quadratic program with affine constraints |
| 来源 | [第 4.3 节](Chapter4Coverage.md#acc-optimum) · 式 (4.36) 的通用几何性质 |
| 数学假设 | 实赋范空间上的逐点问题 $Q$ 满足 `IsQuadraticProgram κ`，完整决策的可行集由有限族仿射不等式给出。 |
| 数学结论 | $Q$ 的可行集是凸集，由各仿射半空间取交得到。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.IsQuadraticProgram.convex`](../ILeanSafeAutonomyCBF/Optimization/RelaxedInterval.lean#L26) |
| 适用限制 | 空集也满足凸性。目标函数是否凸、最优解是否存在均须另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-017"></a>

### OPT-017 · 完整最优决策唯一要求严格正松弛罚权

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A unique optimal pair requires a positive slack penalty |
| 来源 | [第 4.3 节](Chapter4Coverage.md#acc-optimum) · 式 (4.36) 的罚权条件 |
| 数学假设 | `PointProblem` 只有一个实松弛量，受残差下界约束，以非负权重 $w$ 惩罚其平方。完整最优决策 $(u,\delta)$ 存在且唯一。 |
| 数学结论 | $w>0$。若 $w=0$，把最优松弛量增加 $1$ 仍可行且代价相同。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.HasUniqueOptimum.weight_pos`](../ILeanSafeAutonomyCBF/Optimization/RelaxedInterval.lean#L34) |
| 适用限制 | 必要性针对完整决策。零权时输入本身仍可能唯一，见[单点区间测试](../Tests/RelaxedInterval.lean#L62)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-018"></a>

### OPT-018 · 标量区间与松弛仿射行的二次规划表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Three-row quadratic program for scalar tracking with a relaxed affine constraint |
| 来源 | [第 4.3 节](Chapter4Coverage.md#acc-optimum) · 式 (4.36) 的硬约束合并 |
| 数学假设 | 硬输入集等于 $[l,h]$，输入代价为 $((u-r)/m)^2$，软行残差为 $au+b$，各参数在当前状态固定。 |
| 数学结论 | 完整问题满足 `IsQuadraticProgram (Option Bool)`。三行分别编码 $-u\le-l$、$u\le h$、$au-\delta\le-b$，目标为输入代价加 $w\delta^2$。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.isQuadraticProgram_relaxed_Icc`](../ILeanSafeAutonomyCBF/Optimization/RelaxedInterval.lean#L48) |
| 适用限制 | 区间可为空。用于 ACC 时须先证明各硬行的公共输入集等于该区间，并取正质量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-019"></a>

### OPT-019 · 松弛跟踪问题取到最小值的区间判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment exactly on nonempty scalar intervals |
| 来源 | [第 4.3 节](Chapter4Coverage.md#acc-optimum) · 式 (4.36) 的最优解存在性 |
| 数学假设 | 硬输入集为 $[l,h]$，输入代价为 $((u-r)/m)^2$，松弛约束为 $au+b\le\delta$，平方松弛罚权 $w\ge0$。 |
| 数学结论 | 存在全局最优决策当且仅当 $l\le h$。消去松弛量后，只需在紧输入区间上取最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.hasOptimum_iff_relaxed_Icc`](../ILeanSafeAutonomyCBF/Optimization/RelaxedInterval.lean#L80) |
| 适用限制 | 包含退化为单点的区间与零罚权。完整可行集可沿松弛方向无界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="opt-020"></a>

### OPT-020 · 正尺度与正罚权下松弛跟踪最优决策的唯一性判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique optimal pair for scaled scalar tracking with a positive slack penalty |
| 来源 | [第 4.3 节](Chapter4Coverage.md#acc-optimum) · 式 (4.36) 的最优解唯一性 |
| 数学假设 | 硬输入集为 $[l,h]$，松弛约束为 $au+b\le\delta$，目标为 $((u-r)/m)^2+w\delta^2$，$m>0$、$w>0$。 |
| 数学结论 | 存在唯一全局最优决策 $(u,\delta)$ 当且仅当 $l\le h$。最优松弛量可以严格为正，见[库内测试](../Tests/RelaxedInterval.lean#L36)和[独立下游](../integration/Downstream/IntegralDemo/RelaxedInterval.lean#L41)。 |
| Lean 声明 | [`SafeAutonomyCBF.PointProblem.hasUniqueOptimum_iff_relaxed_Icc`](../ILeanSafeAutonomyCBF/Optimization/RelaxedInterval.lean#L118) |
| 适用限制 | 结论针对固定状态的逐点优化。下一采样点可行、采样间安全及最优反馈的正则性均须另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 4 章整改 · 经典候选与实际导数

<a id="feas-059"></a>

### FEAS-059 · 从分项可微性建立经典候选证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Classical candidate from differentiability of the barrier terms |
| 来源 | [第 4 章 P1-01](Chapter4Coverage.md#classical-candidate) · 定义 4.3、式 (4.12) 与 (4.14) |
| 数学假设 | 给定域 $X$ 上的代数候选，固定参考输入 $\bar u$。在每个 $x\in X$ 处，$b,L_fb,L_gb\,\bar u$ 可微，且 $\alpha$ 在 $b(x)$ 可微。 |
| 数学结论 | $B=H_b(\cdot,\bar u)$ 在域内各点可微，得到含原输出和辅助障碍可微性的 `IsClassicalCandidateOn`。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCandidateOn.classical_of_differentiable`](../ILeanSafeAutonomyCBF/Feasibility/Barrier.lean#L113) |
| 适用限制 | 这些是构造证书的充分条件。也可直接证明两函数可微。K 类增益本身不足以保证这一点，见[反例 69](Assumptions.md#candidate-kink-69)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-060"></a>

### FEAS-060 · 同一实际解上两条障碍行的导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Two barrier derivatives along the same closed-loop solution |
| 来源 | [第 4 章 P1-01](Chapter4Coverage.md#classical-candidate) · 式 (4.14) 的沿解解释 |
| 数学假设 | 经典候选证书、闭环解 $y$、$t\in[a,c]$ 且 $y(t)\in X$。取 $u=k(t,y(t))$。 |
| 数学结论 | $b\circ y$ 与 $B\circ y$ 在区间内的导数分别为 $H_b-\alpha(b)$ 和 $H_b+\varphi-\alpha_f(B)$，两项均用实际输入 $u$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsClassicalCandidateOn.along`](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean#L104) |
| 适用限制 | 给出 `HasDerivWithinAt`。单点区间不能据此确定唯一导数值。没有对输入信号求导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-061"></a>

### FEAS-061 · 由原行与残差沿解保持两级安全并给出可行输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety of both levels and a feasible reference input along a solution |
| 来源 | [第 4 章 P1-01](Chapter4Coverage.md#classical-candidate) · 式 (4.14)–(4.15) 的沿解推论 |
| 数学假设 | 经典候选证书、给定留域闭环解、合法参考输入 $\bar u$。初始 $b,B$ 非负，两增益在负半轴非正，实际输入沿全段有 $H_b\ge0$ 和 $\varphi\ge0$。 |
| 数学结论 | 区间内始终 $b,B\ge0$，且固定的 $\bar u$ 始终属于原行安全输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsClassicalCandidateOn.safe_on`](../ILeanSafeAutonomyCBF/Feasibility/Invariant.lean#L122) |
| 适用限制 | 参考输入不必最优。实际输入是否在物理输入集内须另证。未构造闭环解，也未推出参考输入满足增广行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-062"></a>

### FEAS-062 · 残差仿射行与实际导数裕度比较的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Residual row equivalence for actual derivative margins |
| 来源 | [第 4 章 P1-01](Chapter4Coverage.md#classical-candidate) · 式 (4.14) 与直接分支式 (4.15) |
| 数学假设 | 经典候选证书、闭环解 $y$、$a<c$、$t\in[a,c]$ 且 $y(t)\in X$。 |
| 数学结论 | 实际输入属于残差行当且仅当 $(b\circ y)' + \alpha(b)\le (B\circ y)' + \alpha_f(B)$，导数取在 $[a,c]$ 内，包含两个端点。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsClassicalCandidateOn.mem_residualRow_iff`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L162) |
| 适用限制 | 这是两行的相对大小。还需检查原行非负及输入界。状态分支式 (4.16) 的候选 CBF 行另验。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 4 章整改 · 共同输入与整段解存在性

<a id="feas-063"></a>

### FEAS-063 · 从增广可行轨迹恢复原 CBF 问题的可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection of augmented feasibility to the original CBF problem |
| 来源 | [第 4 章 P1-02](Chapter4Coverage.md#realized-input) · 式 (4.17) 与式 (2.20) |
| 数学假设 | 在指定初值和时域上，存在一组满足原 CBF 问题及额外仿射行 $R$ 的状态、控制、松弛轨迹。 |
| 数学结论 | 同一组三条轨迹满足式 (2.20)，因而原 CBF 问题不可行时，增加任意硬行也不可行。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.IsFeasibleWithRow.isFeasible`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L189) |
| 适用限制 | 删行不保留最优性。这里的原问题指 (2.20)，与只要求状态安全的原始 OCP 有别。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-064"></a>

### FEAS-064 · 增广问题可行与整段闭环解实现共同输入的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Augmented feasibility via a realized common input on the full horizon |
| 来源 | [第 4 章 P1-02](Chapter4Coverage.md#realized-input) · 式 (4.17) 的存在量词 |
| 数学假设 | 固定系统、初值、时域和额外仿射行 $R$，CLF 松弛自由。 |
| 数学结论 | 式 (4.17) 可行，当且仅当存在反馈 $k$ 及从指定初值出发的整段解 $z$，使得每个时刻的 $k(t,z(t))$ 同时属于原行安全输入集与 $R(z(t))$ 的输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.isFeasibleWithRow_iff_realized`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L197) |
| 适用限制 | 允许只依赖时间的输入。没有要求反馈正则性或在轨迹外选取合法输入。逐点非空不能替代整段解，见[反例 70](Assumptions.md#candidate-escape-70)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-065"></a>

### FEAS-065 · 安全域上冗余的附加行保持整段可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equivalence of trajectory feasibility under a redundant row on the safe set |
| 来源 | [第 4 章 P1-02](Chapter4Coverage.md#realized-input) · 式 (4.16)–(4.17) 的冗余行判据 |
| 数学假设 | 初始 $b\ge0$，增益在负半轴非正。在 $b\ge0$ 上，每个满足输入界与原行的输入也通过额外行 $R$。 |
| 数学结论 | 由实际原行轨迹的安全性推出附加行成立，故式 (4.17) 与 (2.20) 的可行性等价。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.isFeasibleWithRow_iff_of_redundant`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L214) |
| 适用限制 | 无需在安全域外证明包含关系。等价允许两者都无解，不给出轨迹存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-066"></a>

### FEAS-066 · 由前向完备的共同反馈构造增广可行轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Augmented feasibility from a forward-complete common feedback |
| 来源 | [第 4 章 P1-02](Chapter4Coverage.md#realized-input) · 定理 4.2–4.3 的共同反馈充分条件 |
| 数学假设 | 辅助障碍 $B$ 具有 CBF 证书，初值在其安全集内。局部 Lipschitz 反馈在该集合对所有非负时间满足输入界、辅助行、原行和额外行，且相应闭环前向完备。 |
| 数学结论 | 存在一条从指定初值出发的整段轨迹及实际控制和松弛量，满足式 (4.17)。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.isFeasibleWithRow_of_common_feedback`](../ILeanSafeAutonomyCBF/Synthesis/FeasibilityQP.lean#L227) |
| 适用限制 | 前向完备是充分条件。只要求某个有限时域可行时，可使用 [FEAS-064](#feas-064) 或 [FEAS-023](#feas-023)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-029"></a>

### SD-029 · 由逐段可执行性和后继留域构造采样执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a held execution from admissible steps preserving a domain |
| 来源 | [第 4 章 P1-03](Chapter4Coverage.md#optimal-holds) · 定义 4.1 与第 4.3 节的多步构造 |
| 数学假设 | 给定采样时钟、系统、决策到输入的映射、选取关系和域内初态。对每一段及每个域内起点，存在合格决策，其输入合法，且存在以该输入保持到下一时刻、终点仍在域内的解。 |
| 数学结论 | 存在从指定初态出发、相邻段端点相接的保持执行。每一采样点都在域内，所选决策满足该点的选取关系。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.exists_heldExecution_of_step`](../ILeanSafeAutonomyCBF/SampledData/IntervalSafety.lean#L156) |
| 适用限制 | 只保证至少一条执行。任意执行的安全性、段内留域和时钟覆盖须另证。见[独立下游](../integration/Downstream/IntegralDemo/Held.lean#L145)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-067"></a>

### FEAS-067 · 空域上的原判据与局部判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Empty domain for the original and local candidate tests |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 定义 4.3 |
| 数学假设 | 状态域为空，系统、函数和输入参数任意。 |
| 数学结论 | 原代数候选条件成立，局部候选条件不成立。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.candidate_empty`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L44) |
| 适用限制 | 原直接分支只是在空域上自动成立，不能从中提取状态或不同输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-068"></a>

### FEAS-068 · 从指定延拓恢复全空间纯状态表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State representative from a chosen extension |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 定义 4.3 |
| 数学假设 | 输入表达式在域内由指定一阶状态延拓表示，并与残差一致。 |
| 数学结论 | 忽略输入并取该状态函数，在原接口下取得候选资格。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsStateCandidateOn.candidate`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L50) |
| 适用限制 | 结论适用于重选的代表元，原表达式在域外可以依赖输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-069"></a>

### FEAS-069 · 指定状态延拓给出局部候选资格

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local membership from a state extension |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 定义 4.3 |
| 数学假设 | 给定 `IsStateCandidateOn` 证书。 |
| 数学结论 | 输入表达式具有局部候选资格。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsStateCandidateOn.localCandidate`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L55) |
| 适用限制 | 忘掉具体延拓后，局部资格本身不能指定式 (4.16) 的行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-070"></a>

### FEAS-070 · 局部候选的两个分支

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Direct or state branch of the local candidate test |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 定义 4.3 与式 (4.14) |
| 数学假设 | 给定系统、残差数据、工作域及输入表达式。 |
| 数学结论 | 局部资格等价于非空域上逐点满足残差恒等式且直接依赖输入，或存在满足要求的一阶状态延拓。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.isLocalCandidateOn_iff`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L61) |
| 适用限制 | 直接分支量化环境输入，不要求见证输入合法。这里的局部性只涉及域内取值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-071"></a>

### FEAS-071 · 局部候选资格对域内同值的保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local candidate under equality on the domain |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 式 (4.14) |
| 数学假设 | 原表达式具有局部资格，两表达式在域内对所有输入同值。 |
| 数学结论 | 更换表达式后仍具局部资格。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsLocalCandidateOn.congr`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L76) |
| 适用限制 | 不推出任意两种延拓给出相同的 Lie 导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-072"></a>

### FEAS-072 · 局部候选限制到非空子域

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction of a local candidate to a nonempty subset |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 定义 4.3 |
| 数学假设 | 已有局部资格，给定非空子集。 |
| 数学结论 | 同一输入表达式在该子集上保留局部资格。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsLocalCandidateOn.mono`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L82) |
| 适用限制 | 不能删去非空条件，亦不保证扩大定义域后仍成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-073"></a>

### FEAS-073 · 从定理 4.3 的条件取得指定延拓证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State extension from the hypotheses of Theorem 4.3 |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 定理 4.3 |
| 数学假设 | 给定 `CandidateConditions`，输入表达式在工作域内与相应状态函数一致。 |
| 数学结论 | 以该函数为指定延拓得到 `IsStateCandidateOn`。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.CandidateConditions.stateCandidateOn`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L91) |
| 适用限制 | 使用证书中的一阶相对阶，不能从残差的值独立推断。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-074"></a>

### FEAS-074 · 候选仿射行完全相等的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Characterization of equality of affine candidate rows |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 式 (4.16) |
| 数学假设 | 两状态函数在指定点取值相同，采用相同增益。 |
| 数学结论 | 两条仿射行完全相等当且仅当漂移 Lie 导数和输入 Lie 导数分别相等。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.sameCandidateRowAt_iff_cbfRow_eq`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L103) |
| 适用限制 | 比较给定系数与右端。仅由半空间相等或与输入盒相交后相等，不能反推系数相等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-075"></a>

### FEAS-075 · 候选行相同保持物理可行输入集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality of admissible inputs for matching candidate rows |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 式 (4.16) |
| 数学假设 | 两函数在同一点的取值与两项 Lie 导数分别相同。 |
| 数学结论 | 任意共同增益下，两行与同一物理输入集相交后的集合相同。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.SameCandidateRowAt.safeInputs`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L115) |
| 适用限制 | 集合相同不保证集合非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-076"></a>

### FEAS-076 · 邻域一致时的候选行一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Candidate rows from equality in a neighborhood |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 式 (4.16) |
| 数学假设 | 两函数在指定点的某个环境邻域内相等。 |
| 数学结论 | 函数值、漂移项和输入项在该点相同。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.sameCandidateRowAt_of_eventuallyEq`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L121) |
| 适用限制 | 代数相等不自动给出经典可微性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-077"></a>

### FEAS-077 · 开域上同值的候选行一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Candidate rows from agreement on an open set |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 式 (4.16) |
| 数学假设 | 两函数在开集上相等，指定点在该开集内。 |
| 数学结论 | 该点的函数值和两项 Lie 导数分别一致。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.sameCandidateRowAt_of_isOpen`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L127) |
| 适用限制 | 不直接适用于仅在闭包中的点，未证明全空间表示相等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-078"></a>

### FEAS-078 · 唯一微分点上的候选行一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Candidate rows at a point of unique differentiation |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 式 (4.16) |
| 数学假设 | 两延拓在域内一致，在指定域内点均环境可微，且该点满足 `UniqueDiffWithinAt`。 |
| 数学结论 | 该点的两项 Lie 导数与函数值一致。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.sameCandidateRowAt_of_uniqueDiffWithinAt`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L133) |
| 适用限制 | 包含部分闭域边界。唯一微分性对这一结论是充分条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-079"></a>

### FEAS-079 · 沿系统切向方向的候选行一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Candidate rows from tangency of system directions |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 式 (4.16) |
| 数学假设 | 两延拓在域内一致且在指定域内点环境可微。漂移方向与每个环境输入产生的方向都属于该点的切锥。 |
| 数学结论 | 即使环境导数不唯一，两项 Lie 导数与函数值仍相同。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.sameCandidateRowAt_of_tangent`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L144) |
| 适用限制 | 切向条件只用于比较该点的导数，不推出整个域的不变性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-080"></a>

### FEAS-080 · 同一残差的两个指定延拓给出相同行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Matching rows for two state extensions of the same residual |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 式 (4.14)–(4.16) |
| 数学假设 | 同一残差数据、同一工作域，两份指定延拓证书，指定点在域内且具有唯一微分性。 |
| 数学结论 | 两份证书的延拓在该点给出相同的函数值和 Lie 项。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsStateCandidateOn.sameRow`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L154) |
| 适用限制 | 两输入表示可以不同。单点域一般不能省去几何条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-081"></a>

### FEAS-081 · 定理 4.3 的状态条件沿等值延拓转移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of candidate conditions under a change of extension |
| 来源 | [第 4 章 P2-01](Chapter4Coverage.md#candidate-domain) · 定理 4.3 |
| 数学假设 | 原函数满足 `CandidateConditions`，替换函数在域内同值且逐点环境可微，工作域满足 `UniqueDiffOn`。 |
| 数学结论 | 以相同比例系数转移残差、一阶相对阶、漂移非负、平行控制方向与零输入条件。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.CandidateConditions.congr`](../ILeanSafeAutonomyCBF/Feasibility/CandidateDomain.lean#L163) |
| 适用限制 | 不自动转移整段解存在性、全空间光滑性或最优控制性质。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-082"></a>

### FEAS-082 · 固定合法输入给出可行下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower bound from a fixed admissible input |
| 来源 | [第 4 章 P2-02](Chapter4Coverage.md#lower-bound) · 式 (4.18)–(4.21) |
| 数学假设 | 固定输入属于物理输入集，缩放系数非负，且该输入的原行值在工作域上支配缩放下界。 |
| 数学结论 | 得到逐点可行下界证书，无需该输入取得最大值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasFeasibilityLowerBound.of_input`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L35) |
| 适用限制 | 下界本身可取负值。要推得原行可行还须检查其符号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-083"></a>

### FEAS-083 · 统一极值输入下的下界等价判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower bound criterion with a uniform maximizer |
| 来源 | [第 4 章 P2-02](Chapter4Coverage.md#lower-bound) · 式 (4.11)–(4.12) |
| 数学假设 | 同一个合法输入在工作域内各点最大化原行。 |
| 数学结论 | 下界证书等价于缩放系数非负且缩放下界逐点不超过该输入的行值。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsFeasibilityCorner.lowerBound_iff`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L41) |
| 适用限制 | [反例 63](Assumptions.md#symmetric-63) 的跨零区间没有统一最大化输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-084"></a>

### FEAS-084 · 零缩放等价于全域逐点可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero scaling and pointwise feasibility on a domain |
| 来源 | [第 4 章 P2-02](Chapter4Coverage.md#lower-bound) · 下界修正的退化情形 |
| 数学假设 | 缩放系数为零，工作域和下界函数任意。 |
| 数学结论 | 证书成立当且仅当域内每点原行都有合法可行输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasFeasibilityLowerBound.zero_iff`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L52) |
| 适用限制 | 不能用这个退化情形从更弱条件获得可行性或正裕度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-085"></a>

### FEAS-085 · 紧输入集上的精确裕度判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower bounds via the exact margin on compact input sets |
| 来源 | [第 4 章 P2-02](Chapter4Coverage.md#lower-bound) · 式 (4.18)–(4.21) |
| 数学假设 | 物理输入集非空且紧。 |
| 数学结论 | 证书等价于缩放系数非负且缩放下界不超过原行在输入集上的精确裕度。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasFeasibilityLowerBound.compact_iff`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L66) |
| 适用限制 | 紧性用于确保上确界可达。该等价关系不保证裕度可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-086"></a>

### FEAS-086 · 自治高阶末行的逐点下界判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise lower bounds for the autonomous last row |
| 来源 | [第 4 章 P2-02](Chapter4Coverage.md#lower-bound) · 式 (4.22)–(4.24) |
| 数学假设 | 使用正阶自治递推输出和同一组增益，固定任意时刻。 |
| 数学结论 | 上一级输出的下界证书等价于缩放系数非负且每点存在合法输入使末行值达到缩放下界。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasFeasibilityLowerBound.high_iff`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L77) |
| 适用限制 | 只改写递推末行。对应原书展开式仍需验证展开条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-087"></a>

### FEAS-087 · 非负下界推出原行可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility at a nonnegative lower level |
| 来源 | [第 4 章 P2-02](Chapter4Coverage.md#lower-bound) · 定理 4.2 的逐点充分条件 |
| 数学假设 | 存在逐点下界证书，所考察状态在工作域内且下界非负。 |
| 数学结论 | 物理输入集与原安全行的可行输入集有公共元素。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasFeasibilityLowerBound.feasible`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L85) |
| 适用限制 | 保守下界为负时原行仍可能可行。见[反例 73](Assumptions.md#lower-initial-73)的初态。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-088"></a>

### FEAS-088 · 沿轨迹逐点可微的下界保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Propagation with differentiability at visited states |
| 来源 | [第 4 章 P2-02](Chapter4Coverage.md#lower-bound) · 定理 4.2 的局部比较条件 |
| 数学假设 | 下界证书、留域的闭环解、非负下界初值、所经状态处环境可微、辅助增益在负半轴非正，下界为负时实际输入满足辅助行。 |
| 数学结论 | 整个闭区间内下界非负，且各时刻原行均有合法可行输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasFeasibilityLowerBound.along_of_differentiable`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L92) |
| 适用限制 | 条件检查所有可能的负值时刻。只在零水平集上检查不足以直接调用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-089"></a>

### FEAS-089 · 光滑下界沿实际闭环解保持可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility along a solution via a smooth lower bound |
| 来源 | [第 4 章 P2-02](Chapter4Coverage.md#lower-bound) · 定理 4.2 与式 (4.18)–(4.21) 的补充条件 |
| 数学假设 | 下界证书、留域的闭环解、非负下界初值、连续可微下界、辅助增益在负半轴非正，实际输入全程满足下界比较行。 |
| 数学结论 | 下界全程非负，原行在每个所经状态可行。见证可以随状态变化。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasFeasibilityLowerBound.along`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L108) |
| 适用限制 | 不保证实际输入满足原行，也不构造闭环解。见[反例 73](Assumptions.md#lower-initial-73)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-090"></a>

### FEAS-090 · 自治高阶末行沿实际闭环解保持可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of the autonomous last row along a solution |
| 来源 | [第 4 章 P2-02](Chapter4Coverage.md#lower-bound) · 定理 4.4 的补充条件 |
| 数学假设 | 对正阶自治末行给出下界证书，实际解留域，下界连续可微且初始非负，增益在负半轴非正，实际输入始终满足比较行。 |
| 数学结论 | 沿全段解，下界非负且每个时刻的高阶末行均有合法可行输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasFeasibilityLowerBound.high_along`](../ILeanSafeAutonomyCBF/Feasibility/LowerBound.lean#L117) |
| 适用限制 | 不推出多行联合可行、实际控制安全或整段最优控制问题可解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-023"></a>

### DYN-023 · 常输入解平移至局部时钟

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Time translation of a constant-input solution |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 式 (2.11) 与第 34 页 |
| 数学假设 | 自治控制仿射系统在闭区间上有给定常输入解。 |
| 数学结论 | 以起始时刻为时间原点，平移后的轨迹在相应的局部时间区间上仍满足同一常输入方程。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.constantInput_shift`](../ILeanSafeAutonomyCBF/Dynamics/ConstantInput.lean#L30) |
| 适用限制 | 仅平移时间。未自动改变反馈律、输入或时间尺度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-024"></a>

### DYN-024 · 同初态同常输入的闭区间解唯一性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness on a closed interval with a fixed input |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 式 (2.11) 与定义 4.1 |
| 数学假设 | 同一系统在同一闭区间有两条常输入解，输入相同、初态相同。漂移和增益满足系统内置的局部 Lipschitz 条件。 |
| 数学结论 | 两条解在该区间逐点相等。证明只需在两条轨迹像集的并上取统一 Lipschitz 界。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.constantInput_unique`](../ILeanSafeAutonomyCBF/Dynamics/ConstantInput.lean#L41) |
| 适用限制 | 没有给出解的存在性，也不推出区间外的函数相等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-091"></a>

### FEAS-091 · 指定保持段的域与辅助水平保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Domain membership and nonnegative level on a specified hold |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 定义 4.1 与式 (4.13) |
| 数学假设 | 指定保持段证书、连续可微的辅助水平、负半轴非正的增益、非负的初始水平。 |
| 数学结论 | 实际轨迹在闭段内始终留域且辅助水平非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCertifiedHoldOn.along`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean#L37) |
| 适用限制 | 留域是证书中单独核验的条件。辅助水平安全不自动包含其他约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-092"></a>

### FEAS-092 · 指定保持段的终点性质

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Terminal state of a specified hold |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 定义 4.1 |
| 数学假设 | 给定指定保持段证书以及沿段保持所需的正则性、增益符号和初值。 |
| 数学结论 | 指定解的右端点留域且辅助水平非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCertifiedHoldOn.endpoint`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean#L43) |
| 适用限制 | 若要保证下一次增广 QP 可行，仍须处理附加行的相容性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-093"></a>

### FEAS-093 · 相同初态与常输入下转移保持证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of a hold certificate to a solution with the same initial state |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 定义 4.1 |
| 数学假设 | 已有指定保持段的证书。另一条解使用相同系统、输入和时间区间，初值相同。 |
| 数学结论 | 第二条解也取得该段的证书，终点相同无需另行假设。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCertifiedHoldOn.of_same_initial`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean#L50) |
| 适用限制 | 仅有首末状态相同不保证可以转移，见[反例 74](Assumptions.md#rotation-hold-74)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-094"></a>

### FEAS-094 · 指定保持段证书平移到零起点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Rebasing a hold certificate to local time zero |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 定义 4.1 |
| 数学假设 | 给定绝对时钟下的指定保持段证书。 |
| 数学结论 | 原输入和时间平移后的轨迹在零起点、相同时长的局部区间上通过全部证书条件。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCertifiedHoldOn.shift`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean#L61) |
| 适用限制 | 要求所用向量场与辅助行在该常输入下自治。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-095"></a>

### FEAS-095 · 由指定保持段得到端点证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forgetting execution data in a certified hold |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 定义 4.1 |
| 数学假设 | 正时长、合法常输入、指定轨迹满足方程、全段留域且辅助行非负。 |
| 数学结论 | 两端状态满足原有 `HasCertifiedHold` 关系。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCertifiedHoldOn.forget`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean#L69) |
| 适用限制 | 结论保留一条合格连接的存在性。不得据此指定另一执行过程。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-096"></a>

### FEAS-096 · 端点证书的存在量词分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existential characterization of an endpoint certificate |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 定义 4.1 |
| 数学假设 | 给定系统、辅助水平、增益、工作域及两个端点。 |
| 数学结论 | 原端点证书等价于存在时长、输入与轨迹，使零起点的指定证书成立且两端匹配。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hasCertifiedHold_iff_exists`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean#L76) |
| 适用限制 | 存在量词内的输入、时长和轨迹可以与实际执行不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-097"></a>

### FEAS-097 · 按实际输入和时长恢复指定保持段证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Characterization by an aligned local witness |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 定义 4.1 |
| 数学假设 | 给定实际闭区间解及其常输入。 |
| 数学结论 | 实际证书等价于存在一条同初态、同输入、同持续时间的局部合格解，终点由解唯一性确定。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.isCertifiedHoldOn_iff_aligned`](../ILeanSafeAutonomyCBF/Feasibility/CertifiedHold.lean#L87) |
| 适用限制 | 不能忽略输入或时长。见[旋转系统的时长检验](../Tests/CertifiedHold.lean#L36)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-030"></a>

### SD-030 · 从实际零阶保持段核验拼接状态证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Certification of a stitched zero-order hold |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 定义 4.1 与零阶保持 |
| 数学假设 | 有实际保持执行，指定分段解全段留域，按该段命令计算的辅助行全段非负。 |
| 数学结论 | 拼接状态在相应闭区间上具有指定命令和实际时钟的证书。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.certifiedHoldOn`](../ILeanSafeAutonomyCBF/Synthesis/HeldFeasibility.lean#L28) |
| 适用限制 | 右端点使用本段命令计算左侧导数。下一段可以立即切换输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-031"></a>

### SD-031 · 半开保持区间上的实际输入与辅助行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Auxiliary row for the active held signal |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 第 34 页的半开保持区间 |
| 数学假设 | 指定闭段证书使用该段的采样命令，所考察时刻在左闭右开区间。 |
| 数学结论 | 零阶保持信号在该时刻属于指定轨迹上的合法辅助输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.hold_mem_of_certified`](../ILeanSafeAutonomyCBF/Synthesis/HeldFeasibility.lean#L41) |
| 适用限制 | 右端点由新命令接管，旧证书不能保证新命令满足辅助行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-032"></a>

### SD-032 · 逐段匹配的局部证书保证覆盖时域上的保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Propagation along a held execution with aligned local witnesses |
| 来源 | [第 4 章 P2-03](Chapter4Coverage.md#certified-hold) · 定义 4.1 的多段应用 |
| 数学假设 | 实际保持执行覆盖目标时间集，初态留域、辅助水平初始非负且满足比较正则性。每个合格采样状态有同初态、同命令、同段长的局部证书。 |
| 数学结论 | 拼接状态在所有覆盖时刻留域，辅助水平非负。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.along_of_aligned_holds`](../ILeanSafeAutonomyCBF/Synthesis/HeldFeasibility.lean#L51) |
| 适用限制 | 目标时间集需被段覆盖。未假定采样时钟发散，未证明整条执行存在或最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-012"></a>

### CBF-012 · 半开区间上的非负值延伸到右端点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegativity at a left limit |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 终点闭包引理 |
| 数学假设 | 实函数在 $[a,d)$ 非负，$a<d$，且在 $d$ 沿该区间连续。 |
| 数学结论 | 函数在 $d$ 处仍非负。 |
| Lean 声明 | [`SafeAutonomyCBF.nonneg_endpoint_of_Ico`](../ILeanSafeAutonomyCBF/CBF/HalfOpen.lean#L24) |
| 适用限制 | 空区间不能提供逼近终点的点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-013"></a>

### CBF-013 · 只在切换前检查的区间障碍比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Barrier comparison up to a switch |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 式 (2.11) 与区间解 |
| 数学假设 | 在 $[a,d)$ 上满足方程和障碍行，状态左极限等于终值，障碍连续可微、初值非负，增益在负半轴非正。 |
| 数学结论 | 障碍在 $[a,d]$ 上非负。 |
| Lean 声明 | [`SafeAutonomyCBF.IsSolutionOn.safe_of_cbf_Ico`](../ILeanSafeAutonomyCBF/CBF/HalfOpen.lean#L41) |
| 适用限制 | 不保证终点处的命令满足行约束。单点区间使用给定初值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-098"></a>

### FEAS-098 · 由切换前逐点可行推出终点的一阶见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order endpoint witness from feasibility before a switch |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 式 (4.12) |
| 数学假设 | 正时长，固定合法角点在域内使行值最大，轨迹在半开段留域且逐点存在合法输入，角点余量在终点左连续。 |
| 数学结论 | 终点余量非负且同一角点属于终点安全输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsFeasibilityCorner.endpoint_of_nonempty_Ico`](../ILeanSafeAutonomyCBF/Feasibility/Endpoint.lean#L29) |
| 适用限制 | 不要求轨迹终点属于原域，不证明候选行或下一段可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-099"></a>

### FEAS-099 · 由切换前逐点可行推出终点的高阶见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order endpoint witness from feasibility before a switch |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 式 (4.22)–(4.24) |
| 数学假设 | 自治正阶末行在半开段逐点可行，正时长，段内留域且固定合法角点最大化该行，其余量在终点左连续。 |
| 数学结论 | 终点高阶余量非负，角点通过终点高阶行和物理输入界。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsFeasibilityCorner.high_endpoint_of_nonempty_Ico`](../ILeanSafeAutonomyCBF/Feasibility/Endpoint.lean#L41) |
| 适用限制 | 逐点见证可以不同，未假设极限控制存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-100"></a>

### FEAS-100 · 从一阶行值和残差恢复指定输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A prescribed first-order witness from numerical rows |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 式 (4.13)–(4.15) |
| 数学假设 | 固定输入合法，其余量连续可微且初值非负。半开段解左连续至终点，原行及残差非负，辅助增益在负半轴非正。 |
| 数学结论 | 整个闭段上余量非负，固定输入通过原行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.barrier_of_values_Ico`](../ILeanSafeAutonomyCBF/Feasibility/Endpoint.lean#L53) |
| 适用限制 | 驱动轨迹的控制可能不合法。固定输入无须最大化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-101"></a>

### FEAS-101 · 从切换前的高阶行值和残差恢复指定输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A specified HOCBF witness from half-open numerical rows |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 式 (4.25)–(4.26) |
| 数学假设 | 自治正阶，固定合法输入对应的余量连续可微且初始非负，辅助增益在负半轴非正。只在半开段要求解、末行及残差条件，终点有状态左连续性。 |
| 数学结论 | 高阶余量在闭段非负，指定输入在每一点都是合法高阶见证。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highBarrier_of_values_Ico`](../ILeanSafeAutonomyCBF/Feasibility/Endpoint.lean#L69) |
| 适用限制 | 未断言该输入产生给定轨迹，也未证明整条高阶链安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-102"></a>

### FEAS-102 · 闭区间解上的高阶行值比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Numerical high-order comparison on a closed interval |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 定理 4.4 的行值版本 |
| 数学假设 | 给定闭段解，固定合法输入余量连续可微、初始非负，增益在负半轴非正，实际高阶行值与残差非负。 |
| 数学结论 | 高阶余量非负并恢复固定合法见证。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highBarrier_of_values`](../ILeanSafeAutonomyCBF/Feasibility/Endpoint.lean#L84) |
| 适用限制 | 从 FEAS-036 的旧假设可推出本条的适用条件，非空段使用初始角点判据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-103"></a>

### FEAS-103 · 沿半开段依次比较候选值与可行性余量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Successive comparison of candidate and feasibility margins |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 式 (4.14) 与定理 4.3 |
| 数学假设 | 给定半开段解与终点左连续性，固定输入合法，候选值沿实际解等于残差。两个水平连续可微、初始非负，两增益在负半轴非正，原行与候选行值非负。 |
| 数学结论 | 闭段上两水平非负且指定输入通过原行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.preserve_of_values_Ico`](../ILeanSafeAutonomyCBF/Feasibility/Endpoint.lean#L101) |
| 适用限制 | 仅用沿解等式，未推出指定输入通过候选行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-104"></a>

### FEAS-104 · 切换前高阶行值与候选行值的两次比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order candidate comparison before a switch |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 定理 4.5 的状态候选分支 |
| 数学假设 | 给定末级候选条件、固定合法输入、半开段留域解与终点左连续性。两个水平连续可微且初始非负，两增益在负半轴非正，末行与候选行值非负。 |
| 数学结论 | 闭段上候选值和高阶余量非负，固定输入通过原高阶行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.CandidateConditions.high_preserve_of_values_Ico`](../ILeanSafeAutonomyCBF/Feasibility/Endpoint.lean#L119) |
| 适用限制 | 比较使用候选条件中的残差等式，未将逐点共同可行提升为任意反馈保证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-033"></a>

### SD-033 · 实际保持信号的辅助行保证下一采样点可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order feasibility through the next sample |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 定义 4.1 与式 (4.13) |
| 数学假设 | 实际零阶保持执行，固定输入合法，初始余量非负且余量连续可微，增益在负半轴非正。仅在活动半开段检查辅助行。 |
| 数学结论 | 拼接状态在闭段上余量非负，固定输入始终通过原行。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.feasible_of_hold_Ico`](../ILeanSafeAutonomyCBF/Synthesis/HeldEndpoint.lean#L28) |
| 适用限制 | 不需上一命令延续到下一采样点，不认证新命令。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-034"></a>

### SD-034 · 实际高阶保持段的合法见证延伸至切换点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order feasibility through the next sample |
| 来源 | [第 4 章 P2-04](Chapter4Coverage.md#hold-endpoint) · 定义 4.1 与式 (4.25) |
| 数学假设 | 实际零阶保持执行，固定合法输入的高阶余量初始非负且连续可微，增益在负半轴非正，半开段内实际输入通过辅助行。 |
| 数学结论 | 直到下一采样点（含该点）均有指定的高阶合法见证。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.IsHeldExecution.high_feasible_of_hold_Ico`](../ILeanSafeAutonomyCBF/Synthesis/HeldEndpoint.lean#L45) |
| 适用限制 | 未验证下一命令、其余硬约束或未来轨迹存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-105"></a>

### FEAS-105 · 高阶直接残差约束的输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Membership in the direct residual input set |
| 来源 | [第 4 章 P2-05](Chapter4Coverage.md#direct-residual) · 式 (4.26)–(4.27) |
| 数学假设 | 自治正阶末行 $H$ 和由固定参考输入定义的辅助行 $H_F$，在同一时刻、状态和输入上取值。 |
| 数学结论 | 输入属于直接分支当且仅当它合法且 $0\le H\le H_F$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.mem_highResidualInputs_iff`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L38) |
| 适用限制 | 行值恒等式不提供动力学或最优性结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-106"></a>

### FEAS-106 · 直接残差保证原行与辅助行同时成立

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Direct residual implies simultaneous high-order and auxiliary feasibility |
| 来源 | [第 4 章 P2-05](Chapter4Coverage.md#direct-residual) · 式 (4.22)、(4.25)–(4.27) |
| 数学假设 | 同一物理输入通过高阶末行及直接残差行。 |
| 数学结论 | 直接分支输入集包含于原行和辅助行的合法输入交集。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highResidualInputs_subset_auxiliary`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L47) |
| 适用限制 | 反向包含可失败，见[反例 76](Assumptions.md#direct-residual-76)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-107"></a>

### FEAS-107 · 相对两行联合执行的严格保守性判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict loss relative to simultaneous enforcement |
| 来源 | [第 4 章 P2-05](Chapter4Coverage.md#direct-residual) · 式 (4.26) 的充分性 |
| 数学假设 | 固定状态、时刻和参考输入，对每个合法控制比较原行与辅助行。 |
| 数学结论 | 直接分支严格缩小两行交集，当且仅当存在合法控制满足 $0\le H_F<H$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highResidualInputs_ssubset_auxiliary_iff`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L57) |
| 适用限制 | 严格缩小仍可能保留其他可行输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-108"></a>

### FEAS-108 · 标量直接分支的精确控制区间

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact scalar input interval for the direct branch |
| 来源 | [第 4 章 P2-05](Chapter4Coverage.md#direct-residual) · 式 (4.27) 的标量特例 |
| 数学假设 | 输入盒为 $[l,h]$，对所有输入有 $H=r-u$、$H_F=s-2u$。 |
| 数学结论 | 直接分支恰为 $[l,\min\{h,r,s-r\}]$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highResidualInputs_eq_Icc`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L78) |
| 适用限制 | 上界低于下界时区间为空。斜率假设需独立验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-109"></a>

### FEAS-109 · 标量直接分支的可行域非空判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonempty scalar residual interval |
| 来源 | [第 4 章 P2-05](Chapter4Coverage.md#direct-residual) · 式 (4.27) 的标量特例 |
| 数学假设 | 输入盒为 $[l,h]$，原行和辅助行分别为 $r-u$ 和 $s-2u$。 |
| 数学结论 | 可行域非空当且仅当 $l\le h$、$l\le r$ 且 $l\le s-r$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highResidualInputs_nonempty_iff`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L92) |
| 适用限制 | 只涉及该时刻给定的两行和输入界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-110"></a>

### FEAS-110 · 相对原高阶行的严格收缩判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict reduction of the original scalar input set |
| 来源 | [第 4 章 P2-05](Chapter4Coverage.md#direct-residual) · 式 (4.27) 的标量特例 |
| 数学假设 | 输入盒为 $[l,h]$，原行和辅助行分别为 $r-u$ 和 $s-2u$。 |
| 数学结论 | 直接分支严格缩小原输入集当且仅当 $l\le\min(h,r)$ 且 $s-r<\min(h,r)$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.highResidualInputs_ssubset_iff`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L100) |
| 适用限制 | 此处比较基准只含原行和输入界。与两行交集比较见 [FEAS-107](#feas-107)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-111"></a>

### FEAS-111 · 直接残差逐点问题与物理可行输入等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise feasibility with a singleton residual row |
| 来源 | [第 4 章 P2-05](Chapter4Coverage.md#direct-residual) · 式 (4.27) 的逐点问题 |
| 数学假设 | 高阶逐点问题附加一条直接残差硬约束，CLF 使用自由实值松弛。 |
| 数学结论 | 逐点问题可行当且仅当对应的直接分支输入集非空。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.highPointwise_residual_iff`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L129) |
| 适用限制 | 未断言取得最优值。增加其他硬行时须另验共同输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-112"></a>

### FEAS-112 · 直接残差轨迹的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact trajectory criterion for the direct residual |
| 来源 | [第 4 章 P2-05](Chapter4Coverage.md#direct-residual) · 式 (4.27) 的整段问题 |
| 数学假设 | 给定状态、控制及松弛三条轨迹，比较空附加族与单条直接残差。 |
| 数学结论 | 增广轨迹可行当且仅当未增广轨迹可行且全程 $H\le H_F$。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.highFeasible_residual_iff`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L138) |
| 适用限制 | 初值、动力学、时域和松弛均相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-113"></a>

### FEAS-113 · 同一轨迹由直接残差转为辅助行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Trajectory feasibility under replacement by the auxiliary row |
| 来源 | [第 4 章 P2-05](Chapter4Coverage.md#direct-residual) · 式 (4.25) 与 (4.27) |
| 数学假设 | 给定直接分支的完整可行轨迹。 |
| 数学结论 | 保留原高阶行，将残差行替换为辅助行后，同一状态、控制及松弛仍可行。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.highFeasible_auxiliary_of_residual`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L154) |
| 适用限制 | 反向推断还需行值次序。未证明替换后最优性不变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-114"></a>

### FEAS-114 · 初始逐点冲突排除所有高阶可行轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Initial infeasibility excludes every high-order trajectory |
| 来源 | [第 4 章 P2-05](Chapter4Coverage.md#direct-residual) · 式 (4.27) 的初始必要条件 |
| 数学假设 | 给定高阶约束和任意附加行族，规定初态处的逐点问题不可行。 |
| 数学结论 | 不存在满足相同约束的整段状态、控制与松弛轨迹。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.CBFData.not_exists_highFeasible_of_initial`](../ILeanSafeAutonomyCBF/Synthesis/DirectResidual.lean#L165) |
| 适用限制 | 成立于起点也执行全部硬行的经典轨迹接口。反向一般需构造轨迹。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-014"></a>

### CBF-014 · 全域 CBF 证书在状态域上的限制

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction of a global CBF certificate |
| 来源 | [第 4 章 P2-06](Chapter4Coverage.md#acc-certificate) · 定义 2.3 与例 4.4 |
| 数学假设 | 给定固定增益 $\alpha$ 的全域证书以及任意状态集 $X$。 |
| 数学结论 | 同一增益给出 $X$ 上的 `IsCBFWithOn` 证书。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCBFWith.restrict`](../ILeanSafeAutonomyCBF/CBF/Restricted.lean#L35) |
| 适用限制 | 没有断言轨迹留在该域内。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-015"></a>

### CBF-015 · 受限 CBF 证书的缩域性质

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction to a smaller state domain |
| 来源 | [第 4 章 P2-06](Chapter4Coverage.md#acc-certificate) · 定义 2.3 与例 4.4 |
| 数学假设 | 已知 $X$ 上的受限证书，且 $Y\subseteq X$。 |
| 数学结论 | 同一障碍和增益在 $Y$ 上仍有受限证书。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCBFWithOn.mono`](../ILeanSafeAutonomyCBF/CBF/Restricted.lean#L39) |
| 适用限制 | 不能反向扩大定义域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-016"></a>

### CBF-016 · 全空间上的受限证书与原定义等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equivalence on the full state space |
| 来源 | [第 4 章 P2-06](Chapter4Coverage.md#acc-certificate) · 定义 2.3 |
| 数学假设 | 固定系统、障碍函数和同一增益。 |
| 数学结论 | `IsCBFWithOn` 在全空间上等价于 `IsCBFWith`。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.isCBFWithOn_univ_iff`](../ILeanSafeAutonomyCBF/CBF/Restricted.lean#L43) |
| 适用限制 | 一般子域上的证书可能无法推广至全空间。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-017"></a>

### CBF-017 · 用逐点合法输入构造受限 CBF 证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restricted certificate from admissible witnesses |
| 来源 | [第 4 章 P2-06](Chapter4Coverage.md#acc-certificate) · 定义 2.3 与式 (4.30)–(4.31) |
| 数学假设 | 障碍全局 $C^1$，增益满足 `IsClassKFor`，域内零水平集上 $L_g b\ne0$，域内每个安全点有合法输入使行值非负。 |
| 数学结论 | 得到 $X$ 上的受限证书，无需输入集紧致。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCBFWithOn.of_witness`](../ILeanSafeAutonomyCBF/CBF/Restricted.lean#L48) |
| 适用限制 | 逐点见证未必给出连续反馈，也不保证其它行可同时执行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-018"></a>

### CBF-018 · 受限证书在零水平集上的必要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Boundary upper bound for a restricted CBF |
| 来源 | [第 4 章 P2-06](Chapter4Coverage.md#acc-certificate) · 定义 2.3 与式 (4.30) |
| 数学假设 | $x\in X$、$b(x)=0$，已有受限证书，且所有合法输入上的零增益行均不超过实数 $c$。 |
| 数学结论 | $0\le c$，与证书所用的增益无关。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.IsCBFWithOn.boundary_bound`](../ILeanSafeAutonomyCBF/CBF/Restricted.lean#L59) |
| 适用限制 | 只检查边界一般不足以推出整个域上都有证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="cbf-019"></a>

### CBF-019 · 负的边界行上界排除所有全域 CBF 增益

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global CBF obstruction from a negative boundary bound |
| 来源 | [第 4 章 P2-06](Chapter4Coverage.md#acc-certificate) · 定义 2.3 与式 (4.30) |
| 数学假设 | 某点 $b(x)=0$，存在统一的 $c<0$ 使每个合法输入满足 $L_f b(x)+L_g b(x)u\le c$。 |
| 数学结论 | 不存在使 `IsCBFWith` 成立的增益，即 $\neg$ `IsCBF`。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.not_isCBF_of_boundary_bound`](../ILeanSafeAutonomyCBF/CBF/Restricted.lean#L67) |
| 适用限制 | 单个输入失败不够。无需上确界取到，参见[反例 77](Assumptions.md#acc-boundary-77)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-035"></a>

### SD-035 · 三次速率约束下单段误差的逆平方界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Inverse-square estimate on one hold |
| 来源 | [第 4 章 P2-07](Chapter4Coverage.md#optimal-target) · 式 (4.36)–(4.37) 的项目推广 |
| 数学假设 | $x>0$、$s,L\ge0$、$2Ls\le K$，且 $y\ge x-Lx^3s/(1+Kx^2)$。 |
| 数学结论 | $y>0$ 且 $1/y^2\le1/x^2+2Ls$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.inv_sq_step`](../ILeanSafeAutonomyCBF/SampledData/TrackingError.lean#L28) |
| 适用限制 | 只要求该次变化的下界，可用于未走完的保持段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-036"></a>

### SD-036 · 从逆平方上界恢复正误差下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive error from an inverse-square bound |
| 来源 | [第 4 章 P2-07](Chapter4Coverage.md#optimal-target) · 式 (4.36)–(4.37) 的项目推广 |
| 数学假设 | $x>0$ 且 $1/x^2\le B$。 |
| 数学结论 | $1/\sqrt B\le x$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.error_of_inv_sq`](../ILeanSafeAutonomyCBF/SampledData/TrackingError.lean#L56) |
| 适用限制 | 需要误差符号，平方估计本身不能排除负值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-037"></a>

### SD-037 · 有限采样前缀上的误差正性与逆平方累加

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive tracking error and inverse-square growth on a prefix |
| 来源 | [第 4 章 P2-07](Chapter4Coverage.md#optimal-target) · 式 (4.36)–(4.37) 的项目推广 |
| 数学假设 | 初值 $e_0>0$，$L\ge0$，前 $N$ 段各满足 $2L\Delta_i\le K$。当段首 $e_i>0$ 时，段内有 $e(t)\ge e_i-Le_i^3(t-t_i)/(1+K e_i^2)$。 |
| 数学结论 | 每个 $t\in[t_0,t_N]$ 均有 $e(t)>0$ 及 $1/e(t)^2\le1/e_0^2+2L(t-t_0)$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.inv_sq_prefix`](../ILeanSafeAutonomyCBF/SampledData/TrackingError.lean#L75) |
| 适用限制 | 不要求时钟发散、后续段存在或终点重新优化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-038"></a>

### SD-038 · 闭前缀内任意时刻的跟踪误差下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Time-resolved tracking error on a closed prefix |
| 来源 | [第 4 章 P2-07](Chapter4Coverage.md#optimal-target) · 式 (4.36)–(4.37) 的项目推广 |
| 数学假设 | 初值 $e_0>0$，$L\ge0$，前 $N$ 段各满足 $2L\Delta_i\le K$。当段首 $e_i>0$ 时，段内有 $e(t)\ge e_i-Le_i^3(t-t_i)/(1+K e_i^2)$。 |
| 数学结论 | 每个 $t\in[t_0,t_N]$ 均有 $e(t)\ge1/\sqrt{1/e_0^2+2L(t-t_0)}$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.error_prefix`](../ILeanSafeAutonomyCBF/SampledData/TrackingError.lean#L96) |
| 适用限制 | 下界随时间下降，不能由此推断实际误差下降或收敛。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-039"></a>

### SD-039 · 有限闭时间区间的统一误差下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform tracking error bound on a finite horizon |
| 来源 | [第 4 章 P2-07](Chapter4Coverage.md#optimal-target) · 式 (4.36)–(4.37) 的项目推广 |
| 数学假设 | 初值 $e_0>0$，$L\ge0$，前 $N$ 段各满足 $2L\Delta_i\le K$。当段首 $e_i>0$ 时，段内有 $e(t)\ge e_i-Le_i^3(t-t_i)/(1+K e_i^2)$。 |
| 数学结论 | 整个 $[t_0,t_N]$ 上有 $e(t)\ge1/\sqrt{1/e_0^2+2L(t_N-t_0)}$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.error_horizon`](../ILeanSafeAutonomyCBF/SampledData/TrackingError.lean#L102) |
| 适用限制 | 包含两个端点和 $N=0$，通常弱于使用实际时刻的下界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-040"></a>

### SD-040 · 进入跟踪误差容差带的必要时间

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Necessary elapsed time for a tracking tolerance |
| 来源 | [第 4 章 P2-07](Chapter4Coverage.md#optimal-target) · 式 (4.36)–(4.37) 的项目推广 |
| 数学假设 | 初值 $e_0>0$，$L\ge0$，前 $N$ 段各满足 $2L\Delta_i\le K$。当段首 $e_i>0$ 时，段内有 $e(t)\ge e_i-Le_i^3(t-t_i)/(1+K e_i^2)$。某个 $t\in[t_0,t_N]$ 满足 $e(t)\le\varepsilon$。 |
| 数学结论 | $1/\varepsilon^2-1/e_0^2\le2L(t-t_0)$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.tolerance_time`](../ILeanSafeAutonomyCBF/SampledData/TrackingError.lean#L110) |
| 适用限制 | 只给必要条件，未断言此后一定进入容差带。$L=0$ 时不能除以速率。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-041"></a>

### SD-041 · 闭合速度的绝对值上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Absolute closing speed bound |
| 来源 | [第 4 章 P2-08](Chapter4Coverage.md#stopping-hold) · 式 (4.38) 的项目推广 |
| 数学假设 | $t\in[a,d]$，$w$ 的区间内导数为 $A$，全段满足 $\lvert A\rvert\le C$。 |
| 数学结论 | $\lvert w(t)\rvert\le\lvert w(a)\rvert+C(t-a)$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.closing_speed_bound`](../ILeanSafeAutonomyCBF/SampledData/StoppingMargin.lean#L38) |
| 适用限制 | 允许追近和远离相互切换。该界本身不约束净间距。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-042"></a>

### SD-042 · 单侧加速度界下的净间距下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower gap bound with one-sided acceleration control |
| 来源 | [第 4 章 P2-08](Chapter4Coverage.md#stopping-hold) · 式 (4.38) 的项目推广 |
| 数学假设 | 在 $[a,d]$ 上，$w$ 和 $b$ 的区间内导数分别为 $A$ 和 $-w$，$t\in[a,d]$，全段满足 $A\le C$。 |
| 数学结论 | $b(t)\ge b(a)-w(a)(t-a)-C(t-a)^2/2$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.gap_lower_of_accel_bound`](../ILeanSafeAutonomyCBF/SampledData/StoppingMargin.lean#L51) |
| 适用限制 | 初始闭合速度带符号。单侧界足以控制间距损失，不能据此控制速度平方。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-043"></a>

### SD-043 · 加速度有界时的整段制动距离保证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Stopping margin under bounded acceleration |
| 来源 | [第 4 章 P2-08](Chapter4Coverage.md#stopping-hold) · 式 (4.38) 的项目推广 |
| 数学假设 | 在 $[a,d]$ 上，$w$ 和 $b$ 的区间内导数分别为 $A$ 和 $-w$，$t\in[a,d]$，$D>0$，$C\ge0$，$\lvert A\rvert\le C$。令 $q=\lvert w(a)\rvert$，$h=d-a$，假设 $b(a)\ge qh+Ch^2/2+(q+Ch)^2/(2D)$。 |
| 数学结论 | $b(t)-w(t)^2/(2D)\ge0$，包括右端点。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.stopping_safe_of_accel_bound`](../ILeanSafeAutonomyCBF/SampledData/StoppingMargin.lean#L71) |
| 适用限制 | 必须验证整段加速度界。结论不含旧输入全程满足导数约束或后续无限步可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-044"></a>

### SD-044 · 初始闭合时全轨迹制动安全的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact robust stopping margin for nonnegative initial closing speed |
| 来源 | [第 4 章 P2-08](Chapter4Coverage.md#stopping-hold) · 式 (4.38) 的项目推广 |
| 数学假设 | $a\le d$，$D>0$，$C\ge0$，$v\ge0$。令 $h=d-a$。对给定 $g$，考虑所有 $w(a)=v$、$b(a)=g$、区间内导数满足 $w'=A$、$b'=-w$、$\lvert A\rvert\le C$ 的标量轨迹。 |
| 数学结论 | 所有这些轨迹在 $[a,d]$ 上均有 $b-w^2/(2D)\ge0$，当且仅当 $vh+Ch^2/2+(v+Ch)^2/(2D)\le g$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.stopping_robust_iff`](../ILeanSafeAutonomyCBF/SampledData/StoppingMargin.lean#L93) |
| 适用限制 | 必要性使用恒定加速度 $C$。固定车辆的可执行轨迹族可能更小，初始远离时绝对值条件也可能保守。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-026"></a>

### OCP-026 · 共同常数平移保持最小点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common additive shifts preserve minimizers |
| 来源 | [第 4 章 P2-09](Chapter4Coverage.md#acc-cost) · 第 4.3 节与式 (4.36) 的项目推广 |
| 数学假设 | $x\in S$。对每个 $y\in S$ 均有 $F(y)+c=G(y)$，$c$ 相同。 |
| 数学结论 | $x$ 最小化 $F$ 当且仅当它在同一 $S$ 上最小化 $G$。 |
| Lean 声明 | [`SafeAutonomyCBF.OptimalControl.isMinOn_iff_of_shift`](../ILeanSafeAutonomyCBF/OptimalControl/CostShift.lean#L25) |
| 适用限制 | 必须在共同可行集上核对平移。固定状态允许省去仅依赖状态的常数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-027"></a>

### OCP-027 · 两条轨迹各自平移后的积分比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pairwise order after trajectory-dependent shifts |
| 来源 | [第 4 章 P2-09](Chapter4Coverage.md#acc-cost) · 第 4.3 节与式 (4.36) 的项目推广 |
| 数学假设 | $I(f)=\int_a^b f(t)\,dt$。$f,g,r,s$ 在该区间可积。 |
| 数学结论 | $I(f-r)\le I(g-s)$ 当且仅当 $I(f)-I(g)\le I(r)-I(s)$。 |
| Lean 声明 | [`SafeAutonomyCBF.OptimalControl.integral_sub_le_iff`](../ILeanSafeAutonomyCBF/OptimalControl/CostShift.lean#L32) |
| 适用限制 | 比较前需要计入各条轨迹的平移量。仅有初值相同不足以抵消。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-028"></a>

### OCP-028 · 平移量积分相等时的保序条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Order preservation for equal integrated offsets |
| 来源 | [第 4 章 P2-09](Chapter4Coverage.md#acc-cost) · 第 4.3 节与式 (4.36) 的项目推广 |
| 数学假设 | $I(f)=\int_a^b f(t)\,dt$。$f,g,r,s$ 区间可积，$I(r)=I(s)$。 |
| 数学结论 | $I(f-r)\le I(g-s)$ 当且仅当 $I(f)\le I(g)$。 |
| Lean 声明 | [`SafeAutonomyCBF.OptimalControl.integral_sub_le_iff_of_eq`](../ILeanSafeAutonomyCBF/OptimalControl/CostShift.lean#L41) |
| 适用限制 | 允许两条平移函数逐时刻不同。等积分是保序的充分条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-029"></a>

### OCP-029 · 候选轨迹最小化平移后积分的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact minimizer criterion for shifted running costs |
| 来源 | [第 4 章 P2-09](Chapter4Coverage.md#acc-cost) · 第 4.3 节与式 (4.36) 的项目推广 |
| 数学假设 | $I(f)=\int_a^b f(t)\,dt$。$x\in S$，对每个 $y\in S$，$F_y,R_y$ 都区间可积。 |
| 数学结论 | $x$ 最小化 $I(F_y-R_y)$ 当且仅当对所有 $y\in S$ 均有 $I(R_y)-I(R_x)\le I(F_y)-I(F_x)$。 |
| Lean 声明 | [`SafeAutonomyCBF.OptimalControl.isMinOn_integral_sub_iff`](../ILeanSafeAutonomyCBF/OptimalControl/CostShift.lean#L50) |
| 适用限制 | 针对给定候选和给定轨迹集合。未预设平移前该候选最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-030"></a>

### OCP-030 · 沿各自轨迹的逐时刻支配推出积分最优

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise dominance along paths implies integral optimality |
| 来源 | [第 4 章 P2-09](Chapter4Coverage.md#acc-cost) · 第 4.3 节与式 (4.36) 的项目推广 |
| 数学假设 | $a\le b$，$x\in S$，每条可行轨迹的运行代价 $F_y$ 区间可积。对所有 $t\in[a,b]$ 和 $y\in S$ 有 $F_x(t)\le F_y(t)$。 |
| 数学结论 | $x$ 在 $S$ 上最小化 $\int_a^b F_y(t)\,dt$。 |
| Lean 声明 | [`SafeAutonomyCBF.OptimalControl.isMinOn_integral_of_pointwise`](../ILeanSafeAutonomyCBF/OptimalControl/CostShift.lean#L63) |
| 适用限制 | 比较双方各自的状态与输入，单一状态上的 QP 最优性不能直接提供此前提。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-031"></a>

### OCP-031 · 闭区间连续信号的平方可积性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integrability of squared continuous effort |
| 来源 | [第 4 章 P2-09](Chapter4Coverage.md#acc-cost) · 第 4.3 节与式 (4.36) 的项目推广 |
| 数学假设 | $a\le b$，实值 $f$ 在 $[a,b]$ 上连续。 |
| 数学结论 | $f^2$ 在该区间可积。 |
| Lean 声明 | [`SafeAutonomyCBF.OptimalControl.sq_intervalIntegrable`](../ILeanSafeAutonomyCBF/OptimalControl/SquaredEffort.lean#L22) |
| 适用限制 | 允许零时长。分段信号可先对单段使用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-032"></a>

### OCP-032 · 平方积分非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative squared effort integral |
| 来源 | [第 4 章 P2-09](Chapter4Coverage.md#acc-cost) · 第 4.3 节与式 (4.36) 的项目推广 |
| 数学假设 | $a\le b$，$f$ 为实值函数。 |
| 数学结论 | $0\le\int_a^b f(t)^2\,dt$。 |
| Lean 声明 | [`SafeAutonomyCBF.OptimalControl.integral_sq_nonneg`](../ILeanSafeAutonomyCBF/OptimalControl/SquaredEffort.lean#L27) |
| 适用限制 | Lean 中积分是全函数。将其用作实际代价时须另证可积性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-033"></a>

### OCP-033 · 连续信号平方积分为零的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vanishing squared effort for a continuous signal |
| 来源 | [第 4 章 P2-09](Chapter4Coverage.md#acc-cost) · 第 4.3 节与式 (4.36) 的项目推广 |
| 数学假设 | $a<b$，实值 $f$ 在 $[a,b]$ 上连续。 |
| 数学结论 | $\int_a^b f(t)^2\,dt=0$ 当且仅当 $f$ 在整个闭区间上恒为零。 |
| Lean 声明 | [`SafeAutonomyCBF.OptimalControl.integral_sq_eq_zero_iff`](../ILeanSafeAutonomyCBF/OptimalControl/SquaredEffort.lean#L32) |
| 适用限制 | 正时长和连续性保证结论覆盖端点。一般可积信号只由零积分推出几乎处处为零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-034"></a>

### OCP-034 · 初值非零推出平方积分严格为正

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strictly positive squared effort from a nonzero initial value |
| 来源 | [第 4 章 P2-09](Chapter4Coverage.md#acc-cost) · 第 4.3 节与式 (4.36) 的项目推广 |
| 数学假设 | $a<b$，实值 $f$ 在 $[a,b]$ 上连续且 $f(a)\ne0$。 |
| 数学结论 | $0<\int_a^b f(t)^2\,dt$。 |
| Lean 声明 | [`SafeAutonomyCBF.OptimalControl.integral_sq_pos_of_left`](../ILeanSafeAutonomyCBF/OptimalControl/SquaredEffort.lean#L49) |
| 适用限制 | 初值非零为充分条件。仅在孤立点取非零值的非连续信号不能直接使用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-115"></a>

### FEAS-115 · 下一次求解与截断后非空输入区间

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Next solve and nonempty clipped input interval |
| 来源 | [第 4 章 P3-01](Chapter4Coverage.md#finite-horizon) · 定义 4.1 的有限时域解释 |
| 数学假设 | 采样时刻 $t_i$ 严格递增，$0\le t_i$。 |
| 数学结论 | 当前步有时域内的下一次求解，当且仅当 $[t_{i+1},\min(t_{i+2},T))$ 非空。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.hasNextSolve_iff_nonempty`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean#L29) |
| 适用限制 | 末段允许不足一个采样周期。终点是否另设约束须由模型指定。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-116"></a>

### FEAS-116 · 采样时刻恰为终点时的后继索引

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Successor indices for a horizon ending at a tick |
| 来源 | [第 4 章 P3-01](Chapter4Coverage.md#finite-horizon) · 定义 4.1 的有限时域解释 |
| 数学假设 | 采样时刻严格递增，$t_0\ge0$，终点为 $T=t_n$。 |
| 数学结论 | 第 $i$ 步有时域内的下一次求解，当且仅当 $i+1<n$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.hasNextSolve_tick_iff`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean#L35) |
| 适用限制 | 当 $n=1$ 时没有需验证的后继，仍有第 0 步的初始决策。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-117"></a>

### FEAS-117 · 有限时域可行性与带时钟的原定义等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-horizon feasibility on clocked states |
| 来源 | [第 4 章 P3-01](Chapter4Coverage.md#finite-horizon) · 定义 4.1 的有限时域解释 |
| 数学假设 | 给定时钟、终点 $T$、状态域 $X$、可行性 $F$、水平 $B$ 与各步关系 $R_i$。 |
| 数学结论 | 有限时域后继条件等价于在 $(i,x)$ 上调用原定义，当前域限制为 $x\in X$、$0\le t_i$、$t_{i+1}<T$，转移为 $(i,x)\to(i+1,z)$ 且 $R_i(x,z)$。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.isFeasibilityConstraintUntil_iff_clock`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean#L50) |
| 适用限制 | 检查所有合格状态及全部允许后继，同时要求后继存在。下一状态无需再拥有一个后继才受本次检查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-118"></a>

### FEAS-118 · 固定转移规则下的有限时域判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-horizon criterion for a fixed transition |
| 来源 | [第 4 章 P3-01](Chapter4Coverage.md#finite-horizon) · 定义 4.1 的有限时域解释 |
| 数学假设 | 所有时刻都采用同一关系 $R$，状态域、可行性和水平固定。 |
| 数学结论 | 有限时域后继条件等价于如下蕴含，若存在 $i$ 满足 $0\le t_i$ 且 $t_{i+1}<T$，则 $R$ 满足原来的后继条件。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.isFeasibilityConstraintUntil_const_iff`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean#L65) |
| 适用限制 | 不存在这样的采样索引时，后继义务为空。不能据此判断终点可行或整段安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-119"></a>

### FEAS-119 · 有限时域内已给执行的后继可行性归纳

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility along a supplied execution before the horizon |
| 来源 | [第 4 章 P3-01](Chapter4Coverage.md#finite-horizon) · 定义 4.1 的有限时域解释 |
| 数学假设 | $0\le t_0$，初始状态在域内、可行且水平非负。每个有下一次求解的索引满足有限时域后继条件，给定执行遵循相应转移，合格状态的后继仍在域内且水平非负。 |
| 数学结论 | 对每个 $t_n<T$，执行的第 $n$ 个状态在域内、可行且水平非负。 |
| Lean 声明 | [`SafeAutonomyCBF.SampledData.Schedule.IsFeasibilityConstraintUntil.along`](../ILeanSafeAutonomyCBF/Feasibility/FiniteHorizon.lean#L77) |
| 适用限制 | 结论限于给定链上的采样时刻。未假定采样时刻趋于无穷，不保证覆盖整个时域。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 5.1 节 · 在线执行、参数评分与可行性引导搜索

<a id="learn-001"></a>

### LEARN-001 · 非负层上的幂增益

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Power gain on a nonnegative level |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.4) |
| 数学假设 | 当前递推层 s ≥ 0。 |
| 数学结论 | 奇延拓与 p s^q 一致。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.powerGain_of_nonneg`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L33) |
| 适用限制 | 负层使用本库选定的奇延拓。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-002"></a>

### LEARN-002 · 实幂增益在非负半轴的导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One-sided derivative of the power gain |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.4) |
| 数学假设 | q ≥ 1，s ≥ 0。 |
| 数学结论 | 半轴内导数为 p q s^(q−1)。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.powerGain_hasDerivWithinAt`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L37) |
| 适用限制 | 零点在结论中取右导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-003"></a>

### LEARN-003 · 有界非负区间上的 K 类幂增益

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Class K power gain on a bounded interval |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.4)、定义 2.1 |
| 数学假设 | p > 0，q ≥ 1，d > 0。 |
| 数学结论 | 在 [0,d) 上为 K 类，Lipschitz 界可取 p q d^(q−1)。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.powerGain_isClassK`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L44) |
| 适用限制 | 对 q > 1 未给出无界半轴统一常数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-004"></a>

### LEARN-004 · SP1 漂移递推的幂函数展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Power recursion along the drift in SP1 |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.4) |
| 数学假设 | 当前层非负。 |
| 数学结论 | 递推下一层为沿漂移的全导数加同类型共享的幂增益。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.psi_step`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L145) |
| 适用限制 | 沿实际输入的导数另需低阶系数消失或补末行输入项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-005"></a>

### LEARN-005 · 有限输入盒与二次代价下的 SP1

| 属性 | 内容 |
| --- | --- |
| 英文名称 | SP1 as a quadratic program |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.3) |
| 数学假设 | 有限维输入，有限障碍与盒约束，输入代价为二次函数。 |
| 数学结论 | 输入、HOCBF 和松弛 CLF 构成二次规划。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.isQP_box`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L153) |
| 适用限制 | 不推断严格凸性或可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-006"></a>

### LEARN-006 · 在线决策满足全部约束的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | SP1 decision feasibility |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.3) |
| 数学假设 | 给定参数、采样点及一对控制与松弛量。 |
| 数学结论 | 决策可行等价于输入合法、全部 HOCBF 行非负、CLF 残差不超过松弛量。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.feasible_iff`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L160) |
| 适用限制 | 松弛量只作用于 CLF。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-007"></a>

### LEARN-007 · SP1 逐点可行的共同输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common input criterion for SP1 |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.3) |
| 数学假设 | 给定参数与采样点，标量松弛量无上界。 |
| 数学结论 | 存在可行决策当且仅当同一合法输入满足所有 HOCBF 行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.isFeasible_iff`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L167) |
| 适用限制 | 不蕴含后继采样点可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-008"></a>

### LEARN-008 · 紧输入集上的 SP1 最优解存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment criterion for SP1 on compact input sets |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.3) |
| 数学假设 | 合法输入集紧，输入范数的代价函数连续。 |
| 数学结论 | 存在最优解当且仅当有满足全部硬约束的共同输入。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.hasOptimum_iff`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L177) |
| 适用限制 | 不保证唯一性或整段解的存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-009"></a>

### LEARN-009 · 从 SP1 执行提取共同决策

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sampled witnesses from an SP1 replay |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.3)、算法 1 第 3 步 |
| 数学假设 | 已给完整 SP1 执行，索引严格小于保持段数。 |
| 数学结论 | 提取合法输入、全部硬约束和松弛 CLF 行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Solves.sample`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L185) |
| 适用限制 | 终点无下一次决策义务。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-010"></a>

### LEARN-010 · 保持段的 HOCBF 行推出全部障碍安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety of all obstacles from held HOCBF rows |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.1)、(5.3) 的补充条件 |
| 数学假设 | 完整执行通过初值筛选，系数非负，沿轨迹各层可微、低阶输入项消失，保持输入使每一行全段非负。 |
| 数学结论 | 闭时域内全部输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Solves.safe_of_rows`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L202) |
| 适用限制 | 仅在采样点测试行值不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-011"></a>

### LEARN-011 · 逐障碍保持裕度推出 SP1 轨迹安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | SP1 safety from per-obstacle hold margins |
| 来源 | [第 5.1 节](Chapter5Coverage.md#online) · 式 (5.1)、(5.3) 的补充条件 |
| 数学假设 | 完整执行、沿轨迹正则条件，每段每个障碍的初始裕度覆盖实际行值损失。 |
| 数学结论 | 整个有限闭时域满足 (5.1)。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Solves.safe_of_margin`](../ILeanSafeAutonomyCBF/Learning/Online.lean#L236) |
| 适用限制 | 裕度为充分条件，反例 87 同组算例检验边界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-012"></a>

### LEARN-012 · 首次激活时刻唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of the first activation |
| 来源 | [第 5.1 节](Chapter5Coverage.md#score) · 式 (5.2) |
| 数学假设 | 固定轨迹、控制、时窗及障碍，两个时刻都是行等号集的最小元。 |
| 数学结论 | 两个时刻相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Observation.First.unique`](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L42) |
| 适用限制 | 无存在性结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-013"></a>

### LEARN-013 · 同一观测的评分唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of the activation score |
| 来源 | [第 5.1 节](Chapter5Coverage.md#score) · 式 (5.5) |
| 数学假设 | 同一观测给出两个评分。 |
| 数学结论 | 两次读到的障碍裕度相同。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Observation.Score.unique`](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L45) |
| 适用限制 | 更换最优决策选择规则后须重查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-014"></a>

### LEARN-014 · 从未激活时评分缺失

| 属性 | 内容 |
| --- | --- |
| 英文名称 | No score without contact |
| 来源 | [第 5.1 节](Chapter5Coverage.md#score) · 式 (5.2)、(5.5) |
| 数学假设 | 窗内行值始终非零。 |
| 数学结论 | 任意实数都不是这条观测的评分。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Observation.no_score`](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L50) |
| 适用限制 | 空时窗也满足前提。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-015"></a>

### LEARN-015 · 紧时窗的首次激活判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First contact on a compact window |
| 来源 | [第 5.1 节](Chapter5Coverage.md#score) · 式 (5.5) 的存在性 |
| 数学假设 | 时窗紧，行值在窗上连续。 |
| 数学结论 | 有评分当且仅当存在行值为零的时刻。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Observation.score_exists_iff`](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L56) |
| 适用限制 | 切换可能造成跳跃。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-016"></a>

### LEARN-016 · 有限采样集的首次激活判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First contact on a finite grid |
| 来源 | [第 5.1 节](Chapter5Coverage.md#score) · 式 (5.5) 的离散版本 |
| 数学假设 | 观测时窗有限。 |
| 数学结论 | 有评分当且仅当某个观测点激活。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Observation.score_exists_iff_finite`](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L68) |
| 适用限制 | 不要求连续，不检查采样间等号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-017"></a>

### LEARN-017 · 正标签的准确含义

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive label criterion |
| 来源 | [第 5.1 节](Chapter5Coverage.md#classifier) · 算法 1 第 2–3 步 |
| 数学假设 | 固定筛选域和成功判据。 |
| 数学结论 | 标签为 +1 当且仅当通过筛选且执行成功。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.label_positive_iff`](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L118) |
| 适用限制 | 成功必须按同一个实验解释。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-018"></a>

### LEARN-018 · 负标签与未筛入的区别

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Negative label criterion |
| 来源 | [第 5.1 节](Chapter5Coverage.md#classifier) · 算法 1 第 2–3 步 |
| 数学假设 | 固定筛选域和成功判据。 |
| 数学结论 | 标签为 −1 当且仅当通过筛选但执行失败。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.label_negative_iff`](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L123) |
| 适用限制 | 被筛掉的点没有标签，指定回放失败不排除其他回放。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-019"></a>

### LEARN-019 · 预测可评分点转为真实可行点的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact transfer on scored proposals |
| 来源 | [第 5.1 节](Chapter5Coverage.md#classifier) · 式 (5.6)–(5.8) |
| 数学假设 | 固定离线问题与分类器。 |
| 数学结论 | 预测图包含于验证图当且仅当筛选域中每个被接受且有评分的参数都执行成功。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.transfer_iff`](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L129) |
| 适用限制 | 仅涉及有评分的点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-020"></a>

### LEARN-020 · 预测最优解继承真实最优性的充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of a predicted optimum |
| 来源 | [第 5.1 节](Chapter5Coverage.md#classifier) · 式 (5.6)、(5.8) 的补充条件 |
| 数学假设 | 分类器在筛选域无假阳性，预测问题有最优点，且至少一个真实最优点被接受。 |
| 数学结论 | 预测最优点也是真实最优点，两个最小值相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.Best.transfer`](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L140) |
| 适用限制 | 不保证搜索迭代找到了全局最优点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-021"></a>

### LEARN-021 · 用裕度覆盖证明分类器可靠

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Margin cover for classifier soundness |
| 来源 | [第 5.1 节](Chapter5Coverage.md#classifier) · 式 (5.8) 的定量补充条件 |
| 数学假设 | 裕度非负足以保证成功，样本对域内点的裕度损失至多为 L 乘距离，每个接受点受某个样本裕度覆盖。 |
| 数学结论 | 被接受且通过筛选的点均成功。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.sound_of_cover`](../ILeanSafeAutonomyCBF/Learning/Activation.lean#L149) |
| 适用限制 | 需独立证明全程证书、损失界和覆盖，样本准确率不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-022"></a>

### LEARN-022 · 分类器接受时的零方向

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero direction at an accepted parameter |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，式 (5.10)、(5.12) |
| 数学假设 | H 在当前参数可微，β 属于区间 [−b,a) 上的扩展 K 类，0 ≤ H < a 且方向盒包含零。 |
| 数学结论 | 零方向满足分类器行和方向界。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.zero_mem_guidedDirections`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L45) |
| 适用限制 | 无需梯度非零，只保证当前参数 LP 可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-023"></a>

### LEARN-023 · 最大分类器斜率判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Maximum score slope criterion |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，式 (5.10)、(5.12) 的可行性审查 |
| 数学假设 | H 在当前参数可微，给定盒内最大化 dH 的方向 ν。 |
| 数学结论 | 可行方向存在当且仅当 dH ν + β(H) ≥ 0。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.guidedDirections_nonempty_iff`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L55) |
| 适用限制 | 也适用于 H < 0。最大方向需在给定盒内取到。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-024"></a>

### LEARN-024 · 紧方向盒上的引导最优解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment of a guided linear objective |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，式 (5.12) 与算法 1 |
| 数学假设 | 方向盒紧，分类器行与盒有共同解，目标系数为连续线性泛函。 |
| 数学结论 | 存在满足方向约束并最小化该线性目标的方向。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.exists_guidedMin`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L64) |
| 适用限制 | 允许估计系数，不保证唯一解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-025"></a>

### LEARN-025 · 欧氏方向盒上的精确 LP 取优

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact LP attainment on a Euclidean box |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，式 (5.12) |
| 数学假设 | 有限维欧氏空间，逐分量上下界包含零，H 和 D 在当前点可微，β 属于扩展 K 类且 H 落在其非负自变量区间。 |
| 数学结论 | 存在使真实目标斜率最小的可行方向。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.exists_exactGuidedMin_euclidean`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L76) |
| 适用限制 | 只涉及当前点，未断言新参数可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-026"></a>

### LEARN-026 · 最优线性目标的非正性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonpositive optimal linear cost |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，算法 1 的方向子问题 |
| 数学假设 | 零方向可行，ν 在可行集上最小化给定线性目标 g。 |
| 数学结论 | g ν ≤ 0。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.MinimizesSlope.nonpos`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L89) |
| 适用限制 | 估计斜率的符号需要另行转移到真实斜率。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-027"></a>

### LEARN-027 · 精确 LP 的真实斜率非正

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonpositive exact objective slope |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，式 (5.11)–(5.12) |
| 数学假设 | 求得精确最优方向，β 属于扩展 K 类，H 落在其非负自变量区间，方向盒包含零。 |
| 数学结论 | 真实目标沿最优方向的导数非正。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.IsExactGuidedMin.nonpos`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L94) |
| 适用限制 | 可能为零，单点导数不能保证任意步长下降。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-028"></a>

### LEARN-028 · 搜索时间上的目标链式法则

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Chain rule in search time |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，式 (5.9)、(5.11) |
| 数学假设 | 参数轨迹在闭区间内满足辅助动力学，D 在所考察点可微。 |
| 数学结论 | D 沿轨迹的区间内导数为 dD 作用于当前方向。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.IsParameterFlow.hasDerivWithinAt`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L107) |
| 适用限制 | 须先证明目标的可微性，搜索时间独立于系统时间。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-029"></a>

### LEARN-029 · 连续执行分类器行的接受性保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of classifier acceptance |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，式 (5.8)–(5.10) |
| 数学假设 | 给定辅助轨迹，起点被接受，β 为扩展 K 类，其下端点不高于沿程 H，整段满足引导方向约束。 |
| 数学结论 | 整个搜索区间内 H ≥ 0。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.IsParameterFlow.accepted`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L113) |
| 适用限制 | 要推出在线可行仍需验证分类器接受集的可靠性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-030"></a>

### LEARN-030 · 连续精确寻优保持接受且目标不增

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Acceptance and nonincrease along exact LP flows |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，式 (5.9)–(5.12) |
| 数学假设 | 给定起点被接受的辅助轨迹，沿程 H 在扩展 K 类区间内，方向盒含零且全程取得精确 LP 最优解。 |
| 数学结论 | 沿整段搜索轨迹保持 H ≥ 0，D 关于搜索时间单调不增。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.IsParameterFlow.accepted_antitone`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L127) |
| 适用限制 | 未证明流的存在性或全局最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-031"></a>

### LEARN-031 · 严格下降方向的短步保证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Accepted descent for sufficiently short steps |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，式 (5.11)–(5.12) 的离散补充条件 |
| 数学假设 | H 和 D 在当前点可微，真实目标斜率严格负，H 严格正或 H 为零且分类器斜率严格正。 |
| 数学结论 | 沿该方向所有充分小的正步长都使 H 严格正且 D 严格下降。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.accepted_descent_smallStep`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L145) |
| 适用限制 | 无固定步长界，参数定义域仍须独立检验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-032"></a>

### LEARN-032 · 估计斜率的单侧误差裕度

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One-sided error margin for estimated slopes |
| 来源 | [第 5.1 节](Chapter5Coverage.md#directions) · §5.1.4，算法 1 的扰动估计补充条件 |
| 数学假设 | ν 最小化引导 LP 的估计斜率，D 可微，返回方向真实斜率减估计值至多 ε，某个可行方向的估计斜率小于 −ε，且起点严格被接受或在边界严格向内。 |
| 数学结论 | 沿返回方向取充分小的正步长，H 严格正且真实目标 D 严格下降。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.MinimizesSlope.descent_of_error`](../ILeanSafeAutonomyCBF/Learning/GuidedStep.lean#L168) |
| 适用限制 | 需独立给出误差界，随机扰动本身未提供该界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-033"></a>

### LEARN-033 · 有限预算搜索有返回结果

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a finite search result |
| 来源 | [第 5.1 节](Chapter5Coverage.md#search) · 算法 1 修正版 |
| 数学假设 | 给定估计器、初始记录和有限预算。 |
| 数学结论 | 存在一次符合搜索规则的运行及返回记录。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.exists_run`](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L87) |
| 适用限制 | 不要求估计存在，未验证的初值不能据此获得可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-034"></a>

### LEARN-034 · 两条分支复核后保持可行且评分不增

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Verified incumbent invariant |
| 来源 | [第 5.1 节](Chapter5Coverage.md#search) · 算法 1 修正版 |
| 数学假设 | 初始记录通过全部验证，运行遵守两分支共同验收规则。 |
| 数学结论 | 返回点通过筛选、执行成功、评分有依据且不大于初始值。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.Run.verified`](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L105) |
| 适用限制 | 不要求分类器准确，也未推出全局最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-035"></a>

### LEARN-035 · 已知最优记录的保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of a known optimum |
| 来源 | [第 5.1 节](Chapter5Coverage.md#search) · 算法 1 修正版 |
| 数学假设 | 初始记录已在真实可行评分图上全局最优。 |
| 数学结论 | 任意有限运行的结果仍最优，评分相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.Run.preserve_best`](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L115) |
| 适用限制 | 可以更换同分参数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-036"></a>

### LEARN-036 · 仅比较分数的更新何时可靠

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact condition for a score-only update |
| 来源 | [第 5.1 节](Chapter5Coverage.md#search) · 算法 1 的 GD 回退分支 |
| 数学假设 | 固定当前点、预算和提案规则。 |
| 数学结论 | 仅比较评分即能安全更新记录，当且仅当每个有合格分数的提案都通过筛选与实际执行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.score_only_iff`](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L122) |
| 适用限制 | 此处只保证记录有效，无采样间安全结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-037"></a>

### LEARN-037 · 连续参数搜索沿途的在线成功条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Online success along a parameter flow |
| 来源 | [第 5.1 节](Chapter5Coverage.md#search) · 式 (5.9)–(5.10) 的补充条件 |
| 数学假设 | 初始被接受，参数流在筛选域内并持续执行分类行，扩展 K 类和取值下界有效，分类器可靠。 |
| 数学结论 | 搜索区间内每个参数通过在线成功判据。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.IsParameterFlow.success`](../ILeanSafeAutonomyCBF/Learning/ParameterSearch.lean#L138) |
| 适用限制 | 搜索时间与物理时间相互独立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-038"></a>

### LEARN-038 · 给定试验的采样评分存在，当且仅当某个网格指令使指定行取等

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sampled score existence for a supplied trial |
| 来源 | [第 5.1 节](Chapter5Coverage.md#replay) · 式 (5.3)、(5.5) |
| 数学假设 | 给定试验 r、参数、障碍及有限网格长度 n，读取下标 k < n 的记录。 |
| 数学结论 | 存在采样评分当且仅当至少一个网格指令使对应状态处的指定 HOCBF 行值为零。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.sampled_score_iff`](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L53) |
| 适用限制 | 未假设初态一致、可行、最优或已执行。终点不增加指令。实际求解与执行见 [LEARN-262](#learn-262) 至 [LEARN-265](#learn-265)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-039"></a>

### LEARN-039 · 连续首次激活恰在采样点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical contact at an update |
| 来源 | [第 5.1 节](Chapter5Coverage.md#replay) · 式 (5.2)、(5.5) |
| 数学假设 | 实际首次激活时刻为执行窗内的决策时刻。 |
| 数学结论 | 该时刻也是首次采样激活时刻。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.physical_first_at_tick`](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L66) |
| 适用限制 | 切换点用新命令，逆向需另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-040"></a>

### LEARN-040 · 返回参数通过原在线问题

| 属性 | 内容 |
| --- | --- |
| 英文名称 | SP1 replay at a checked search result |
| 来源 | [第 5.1 节](Chapter5Coverage.md#replay) · 算法 1 与式 (5.3) |
| 数学假设 | 初始化已验证，按同一输入记录、终点试验和计分模式完成搜索。 |
| 数学结论 | 参数满足式 (5.4) 的域限制，给定轨迹全程逐步最优并通过终点测试，评分不增。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.run_solves`](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L81) |
| 适用限制 | 取全空间目标时只核验给定时域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-041"></a>

### LEARN-041 · 从搜索结果到实际连续安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical safety at a checked search result |
| 来源 | [第 5.1 节](Chapter5Coverage.md#replay) · 算法 1 与式 (5.1) |
| 数学假设 | 已验证初值及受检运行，返回轨迹满足正则要求，逐段逐障碍有保持裕度。 |
| 数学结论 | 同一实验的整条物理轨迹满足全部障碍约束。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.run_safe`](../ILeanSafeAutonomyCBF/Learning/Replay.lean#L91) |
| 适用限制 | 换初态或环境须重证裕度与运行条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 5.2.1–5.2.3 节 · 状态标签与可行性前向不变性

<a id="learn-042"></a>

### LEARN-042 · 同时平移不改变相对特征

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Translation of relative position features |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · §5.2.3 |
| 数学假设 | 位置空间为加法交换群，障碍与系统位置作同一平移。 |
| 数学结论 | 相对位置与保留的状态分量不变。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.relativeState_translate`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L28) |
| 适用限制 | 尚需单独验证物理标签能否转移。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-043"></a>

### LEARN-043 · 特征允许精确分类的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact representation by features |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · 式 (5.20) |
| 数学假设 | 给定特征映射、真值谓词和比较域。 |
| 数学结论 | 存在符号完全正确的实值分类器当且仅当域内相同特征具有相同标签。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.exists_fitsStates_iff`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L41) |
| 适用限制 | 不承诺光滑性或可训练性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-044"></a>

### LEARN-044 · 逐障碍检验的输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of a single isolated obstacle |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · 定义 5.1 |
| 数学假设 | 固定状态、时间、参数及障碍，保留原输入域与自由松弛。 |
| 数学结论 | 孤立 QP 可行当且仅当某个允许输入使该行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.isolated_feasible_iff`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L125) |
| 适用限制 | 不同障碍可用不同输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-045"></a>

### LEARN-045 · 正标签所需的真实执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive label characterization |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · §5.2.3 |
| 数学假设 | 固定状态、步数与回放。 |
| 数学结论 | 正标签等价于步数为正、前 n−1 段最优且按保持命令演化、全部 n 次 QP 可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.positive_label_iff`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L132) |
| 适用限制 | 末次只判可行，不要求再执行一段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-046"></a>

### LEARN-046 · 负标签的失败见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Negative label characterization |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · §5.2.3 |
| 数学假设 | 固定状态、步数与回放。 |
| 数学结论 | 负标签等价于窗口内存在一个最优执行前缀，其下一次决策不可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.negative_label_iff`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L146) |
| 适用限制 | 缺少记录或没有取到最优值不构成不可行见证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-047"></a>

### LEARN-047 · 同一记录的正负标签互斥

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exclusion of opposite replay labels |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · §5.2.3 |
| 数学假设 | 同一初态、步数与回放给出负标签。 |
| 数学结论 | 该回放不能同时给出正标签。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.QPLabel.not_positive`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L157) |
| 适用限制 | 不同最优选解可能对应不同记录。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-048"></a>

### LEARN-048 · 单步标签等价于初始 QP 可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One-step labeling and point feasibility |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · 式 (5.3) 与 §5.2.3 |
| 数学假设 | 在给定初态查询一次。 |
| 数学结论 | 存在正标签回放当且仅当初始采样点的 QP 可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.hasQPPath_one_iff`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L162) |
| 适用限制 | 不含下一步可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-049"></a>

### LEARN-049 · 固定正标签回放的截短

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Prefix of a positive replay |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · 注记 5.2 |
| 数学假设 | 同一回放有 n 步正标签，0 < k ≤ n。 |
| 数学结论 | 该回放也有 k 步正标签。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.QPLabel.prefix`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L178) |
| 适用限制 | 不允许截短为空窗口。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-050"></a>

### LEARN-050 · 多步可行域随窗口延长而缩小或不变

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Antitonicity in the decision horizon |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · 注记 5.2 |
| 数学假设 | 存在 n 步正回放，0 < k ≤ n。 |
| 数学结论 | 存在 k 步正回放。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.HasQPPath.prefix`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L185) |
| 适用限制 | 反向不成立，见反例 89。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-051"></a>

### LEARN-051 · 完整 SP1 提供正标签

| 属性 | 内容 |
| --- | --- |
| 英文名称 | An SP1 solution supplies positive labels |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · §5.1 与 §5.2.3 |
| 数学假设 | SP1 步数为正且存在指定的完整最优执行。 |
| 数学结论 | 同一回放在原初态和完整步数下有正标签。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Solves.positive_label`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L191) |
| 适用限制 | 正标签未必满足初值筛查或末次执行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-052"></a>

### LEARN-052 · 规则性与非规则性的互补条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Complementarity of obstacle classes |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · 定义 5.1 |
| 数学假设 | OCP 可行初态比较域非空，决策数为正。 |
| 数学结论 | 存在一对标签真值不同的初态当且仅当规则性不成立。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.irregular_iff_not_regular`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L198) |
| 适用限制 | 需由调用者确认比较域的 OCP 可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-053"></a>

### LEARN-053 · 规则障碍下推广一个正见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of a feasible regular start |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#state-labels) · 定义 5.1 |
| 数学假设 | 规则性成立且域内至少有一个初态存在成功路径。 |
| 数学结论 | 域内每个初态都有该孤立问题的成功路径。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.IsRegularObstacle.all_of_witness`](../ILeanSafeAutonomyCBF/Learning/StateLabels.lean#L212) |
| 适用限制 | 规则性本身允许全部失败。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-054"></a>

### LEARN-054 · 可行域由不变子集覆盖

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariant cover of feasible starts |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#def52) · 定义 5.2 |
| 数学假设 | 同一闭环下若干前向不变子集包含于可行域并覆盖所有可行初态。 |
| 数学结论 | 可行域满足前向不变性。 |
| Lean 声明 | [`SafeAutonomyCBF.IsFeasibilityForwardInvariant.of_cover`](../ILeanSafeAutonomyCBF/Feasibility/Forward.lean#L30) |
| 适用限制 | 各子集使用的闭环必须相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-055"></a>

### LEARN-055 · 每个可行初态都有全程可行解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a globally feasible solution |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#def52) · 定义 5.2 的非空版本 |
| 数学假设 | 可行性前向不变，闭环前向完备，初态可行。 |
| 数学结论 | 存在从该状态出发且每一非负时刻均在可行域的全局解。 |
| Lean 声明 | [`SafeAutonomyCBF.IsFeasibilityForwardInvariant.exists_feasible`](../ILeanSafeAutonomyCBF/Feasibility/Forward.lean#L39) |
| 适用限制 | 仅有不变性不提供解的存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-056"></a>

### LEARN-056 · 固定时长 OCP 重新求解的量词

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Fixed-horizon OCP restart criterion |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#def52) · 定义 5.2 与式 (2.17)–(2.19) |
| 数学假设 | 固定原问题、反馈与时长，从零开始考虑全局解。 |
| 数学结论 | 可行初态集不变等价于每条合格解每个非负时刻都有新问题的状态和输入见证。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.feasibilityForwardInvariant_iff`](../ILeanSafeAutonomyCBF/Feasibility/Forward.lean#L52) |
| 适用限制 | 各次可行轨迹可以不同，不缩短时域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-057"></a>

### LEARN-057 · 联合分类完全准确的双包含

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact joint classification by two inclusions |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#score52) · 式 (5.20) |
| 数学假设 | 给定联合接受域与目标域。 |
| 数学结论 | 全域精确等价于无假阳性且接受域覆盖目标域。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.exact_iff`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L46) |
| 适用限制 | 有限样本一致不保证双包含。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-058"></a>

### LEARN-058 · 逐项精确与联合可靠性的关系

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer from individual exact classifiers |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#score52) · 式 (5.20) |
| 数学假设 | 每项非负判定与对应集合的成员关系等价。 |
| 数学结论 | 联合接受无假阳性当且仅当所有单项集合的交集包含于目标域。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.sound_iff_of_individual`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L51) |
| 适用限制 | 逐项见证未必是共同输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-059"></a>

### LEARN-059 · 从单障碍回放标签转移到指定目标

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of isolated state labels |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#score52) · §5.2.3 与式 (5.20) |
| 数学假设 | 各分类器对相应孤立障碍的指定步数正标签全域准确。 |
| 数学结论 | 联合可靠当且仅当每个逐项均有正回放的状态属于目标域。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.sound_iff_of_labels`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L61) |
| 适用限制 | 不能默认有限步回放与真实 OCP 等价。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-060"></a>

### LEARN-060 · 完整高阶初值蕴含联合接受

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Initial levels imply acceptance |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#row52) · 定理 5.1 初值审查 |
| 数学假设 | 每个阶数为正且第 0 至 m−1 层非负。 |
| 数学结论 | 各分类分数非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.core_subset`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L88) |
| 适用限制 | 高阶时逆向可能失败。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-061"></a>

### LEARN-061 · 一阶分类器的精确初值域

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order initial set |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#row52) · 定理 5.1 一阶情形 |
| 数学假设 | 全部阶数等于 1。 |
| 数学结论 | 完整初值域等于联合接受域。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.core_eq_of_order_one`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L92) |
| 适用限制 | 不蕴含分类精度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-062"></a>

### LEARN-062 · 式 (5.21) 与自治书式一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Autonomous specialization of the printed row |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#row52) · 式 (5.21) |
| 数学假设 | 指定分类器阶数为正。 |
| 数学结论 | 学习约束的输入集等于对应自治式 (3.7) 的输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.inputs_eq_bookInputs`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L102) |
| 适用限制 | 表达式等同不保证导数适用或存在控制。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-063"></a>

### LEARN-063 · 式 (5.21) 等价于递推输入条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality with the recursive HOCBF input set |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#row52) · 式 (5.21) |
| 数学假设 | 相对阶、递推链、增益项可微性与符号证书，时间非负。 |
| 数学结论 | 对每个实例两种输入集相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.inputs_eq_hocbfInputs`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L120) |
| 适用限制 | 对相对坐标须求复合输出在实际系统下的导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-064"></a>

### LEARN-064 · 共同控制保持所有高阶层

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of all initial levels |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#theorem51) · 定理 5.1 的区间版本 |
| 数学假设 | 有正则证书，闭区间起点非负且所有初值层合格，给定解上实际控制始终满足共同输入条件。 |
| 数学结论 | 区间上每个状态均属于完整高阶域。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.core_on`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L136) |
| 适用限制 | 只在采样点检验不充分。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-065"></a>

### LEARN-065 · 无假阳性下给定解保持可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Along-solution feasibility under soundness |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#theorem51) · 定理 5.1 的内近似版本 |
| 数学假设 | 正则证书、接受域包含于目标域、给定全局解从完整高阶域出发并全程满足式 (5.21)。 |
| 数学结论 | 该解在每个非负时刻均属于目标域。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.feasible_along`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L159) |
| 适用限制 | 未覆盖的可行初态没有保证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-066"></a>

### LEARN-066 · 高阶域覆盖下的可行性前向不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility invariance by a certified core |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#theorem51) · 定义 5.2 与定理 5.1 |
| 数学假设 | 完整高阶域与目标域相等，具备正则证书，所有可行起点解上同一控制器全程合格。 |
| 数学结论 | 目标域满足定义 5.2。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.forwardInvariant`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L171) |
| 适用限制 | 双包含是这条证明路线的充分条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-067"></a>

### LEARN-067 · 补全高阶初值的定理 5.1

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Corrected feasibility forward invariance theorem |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#theorem51) · 定理 5.1 条件版 |
| 数学假设 | 全域联合分类准确，具备正则证书，每个可行初态的所有正阶初值层合格，所有相应解上共同控制逐时合格。 |
| 数学结论 | 所有可行初态的给定全局解均保持可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.forwardInvariant_of_exact`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L197) |
| 适用限制 | 解的存在性单列，见 LEARN-055。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-068"></a>

### LEARN-068 · 一阶精确分类的可行性保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact first-order feasibility invariance |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#theorem51) · 定理 5.1 的一阶推论 |
| 数学假设 | 正则证书、联合分类全域精确、各阶数为一，每条可行起点解全程选用共同输入。 |
| 数学结论 | 目标可行域满足定义 5.2。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.forwardInvariant_one`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L207) |
| 适用限制 | 不将一阶初值推广为高阶条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-069"></a>

### LEARN-069 · 同一物理系统上每次 OCP 均可重启

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasible OCP restarts on the same plant |
| 来源 | [第 5.2.1–5.2.3 节](Chapter5Coverage.md#theorem51) · 定理 5.1 的 OCP 版本 |
| 数学假设 | 同一系统、正则证书、给定全局解、高阶初值、联合接受域无假阳性且全程满足共同输入条件。 |
| 数学结论 | 每个非负时刻都存在原固定时长 OCP 的可行状态轨迹与输入。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.ocp_restarts`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L219) |
| 适用限制 | 不要求见证是当前反馈，未声称最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 式 (5.22) 与第 5.2.4–5.2.5 节 · 增广 QP、反馈训练与泛化

<a id="learn-070"></a>

### LEARN-070 · 学习行的仿射表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine representation of the learned input row |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.21)–(5.22) |
| 数学假设 | 指定状态、输入、增益与阶数。 |
| 数学结论 | 满足学习输入条件恰好意味着输入允许且通过仿射上界。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.mem_inputs_iff`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L31) |
| 适用限制 | 纯代数等价不核验相对阶。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-071"></a>

### LEARN-071 · 增广问题的二次规划表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic program representation of the augmented problem |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) |
| 数学假设 | 有限维输入、有限盒约束、有限障碍族及二次努力项。 |
| 数学结论 | 每个实例提供两条硬行，连同输入盒和软行组成有限二次规划。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_isQP_box`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L64) |
| 适用限制 | 一般代价函数未必是二次型。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-072"></a>

### LEARN-072 · 增广决策的可行性分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of an augmented decision |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) |
| 数学假设 | 固定参数、时间、状态和同一决策对。 |
| 数学结论 | 通过原问题且同一输入满足全部学习行，恰好等于增广可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_feasible_iff`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L71) |
| 适用限制 | 分别使用不同输入不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-073"></a>

### LEARN-073 · 自治系统的两组展开式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Both Lie expansions for autonomous outputs |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) 逐式核对 |
| 数学假设 | 原输出自治且链正则，时刻非负。 |
| 数学结论 | 决策可行等价于输入允许、两组自治 Lie 展开皆非负且 CLF 满足松弛上界。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_feasible_iff_autonomous`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L87) |
| 适用限制 | 按各输出取阶，学习行的动力学解释另需学习链正则。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-074"></a>

### LEARN-074 · 增广可行的共同输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common input criterion for augmented feasibility |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) |
| 数学假设 | 同一物理系统和采样点，CLF 标量松弛无上界。 |
| 数学结论 | 增广问题有解当且仅当存在一个允许输入同时通过全部物理行和学习行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_isFeasible_iff`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L109) |
| 适用限制 | 不蕴含最小值取到或下一步可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-075"></a>

### LEARN-075 · 增广最优解存在的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment in the augmented problem |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) 补充条件 |
| 数学假设 | 允许输入集紧且努力函数连续。 |
| 数学结论 | 存在最优对当且仅当存在两组硬行的共同输入。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_hasOptimum_iff`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L121) |
| 适用限制 | 未断言唯一性或反馈正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-076"></a>

### LEARN-076 · 增广决策域包含于原域

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Inclusion of augmented decisions |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) |
| 数学假设 | 固定同一点和原问题参数。 |
| 数学结论 | 增广可行对集合包含于原可行对集合。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_subset`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L129) |
| 适用限制 | 不比较两条闭环轨迹。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-077"></a>

### LEARN-077 · 同一决策的代价保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unchanged cost at a fixed decision |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) |
| 数学假设 | 同一输入与松弛。 |
| 数学结论 | 增广前后目标函数值相同。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_cost`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L134) |
| 适用限制 | 该决策可能不再可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-078"></a>

### LEARN-078 · 增广最优代价下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower bound on the augmented minimum |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) |
| 数学假设 | 两个问题均有给定最优对。 |
| 数学结论 | 增广最小值不低于原最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.cost_le_augmented`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L138) |
| 适用限制 | 只比较同一点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-079"></a>

### LEARN-079 · 原优化解保留判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Survival of an original minimizer |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) |
| 数学假设 | 给定原最优对。 |
| 数学结论 | 仍为增广最优对当且仅当其输入通过全部学习条件。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.optimal_augmented_iff`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L144) |
| 适用限制 | 允许有其他最优解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-080"></a>

### LEARN-080 · 两个最小值相等的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality criterion for the two attained minima |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) |
| 数学假设 | 两边均取得最小值。 |
| 数学结论 | 等价于至少一个原最优输入满足学习行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.cost_eq_augmented_iff`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L150) |
| 适用限制 | 无需每个原最优解都保留。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-081"></a>

### LEARN-081 · 保持段终点的增广可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Augmented feasibility at the next tick |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#augmented) · 式 (5.22) 与定理 5.1 |
| 数学假设 | 实际常输入解、非负起时、学习链正则、各层初值合格、全段共同学习输入，终点时刻核心域内有两组硬行的共同输入。 |
| 数学结论 | 终点留在核心域且增广问题可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_next`](../ILeanSafeAutonomyCBF/Learning/AugmentedQP.lean#L165) |
| 适用限制 | 下一控制可换，不能省去共同输入条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-082"></a>

### LEARN-082 · 首轮只筛初始安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First round screens only initial safety |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#training) · §5.2.4 图 5.5 |
| 数学假设 | 当前无学习曲面。 |
| 数学结论 | 通过初筛当且仅当初始安全。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.admitted_none`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L28) |
| 适用限制 | 尚未判定式 (5.3) 可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-083"></a>

### LEARN-083 · 后续轮同时筛初始分数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Later rounds screen the current score |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#training) · §5.2.4 图 5.5 |
| 数学假设 | 给定当前曲面。 |
| 数学结论 | 通过初筛等价于初始安全且当前分数非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.admitted_some`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L32) |
| 适用限制 | 通过零分边界不保证式 (5.22) 可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-084"></a>

### LEARN-084 · 停止判据的计数形式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Count form of the stopping test |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#training) · §5.2.4 图 5.5 |
| 数学假设 | 按保留样本累计实际 QP 次数。 |
| 数学结论 | 停止等价于调用次数为正且失败数严格小于阈值乘调用次数。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.stops_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L88) |
| 适用限制 | 相等时继续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-085"></a>

### LEARN-085 · 小阈值下的零失败判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero failures at a small threshold |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#training) · §5.2.4 图 5.5 |
| 数学假设 | 调用次数为正且其与正阈值之积至多为一。 |
| 数学结论 | 停止当且仅当本批失败集为空。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.stops_iff_no_failures`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L97) |
| 适用限制 | 被筛掉的样本不计入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-086"></a>

### LEARN-086 · 固定标签的准确率比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Accuracy comparison on fixed labels |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#training) · §5.2.4 反馈训练 |
| 数学假设 | 相同非空评估集和标签且保留每个原先判对的点。 |
| 数学结论 | 新准确率不低于旧准确率。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.HasAccuracy.mono`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L110) |
| 适用限制 | 跨批次标签变化时不能直接使用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-087"></a>

### LEARN-087 · 预测不可行域缩小的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact condition for shrinking the predicted infeasible set |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#training) · §5.2.4 反馈训练 |
| 数学假设 | 固定比较域与两个分类分数。 |
| 数学结论 | 预测不可行域不扩大当且仅当原先接收的点仍被接收。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.shrink_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L121) |
| 适用限制 | 不比较真实 QP 可行域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-088"></a>

### LEARN-088 · 保留样本的精确判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact characterization of retained draws |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#training) · §5.2.4 图 5.5 |
| 数学假设 | 批次完整且逐条标签经过核验。 |
| 数学结论 | 保留的编号恰为原样本中通过初筛者。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.Recorded.mem_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L167) |
| 适用限制 | 不证明抽样无偏。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-089"></a>

### LEARN-089 · 失败数与求解次数的界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Bounds on failures and solver calls |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#training) · §5.2.4 不可行率 |
| 数学假设 | 已核验每条记录的实际调用次数。 |
| 数学结论 | 失败数不超过保留数且保留数不超过调用数。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.Recorded.counts`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L173) |
| 适用限制 | 多步判定时分母可大于样本数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-090"></a>

### LEARN-090 · 单轮不可行率的范围

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Bounds on the per-round infeasibility rate |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#training) · §5.2.4 不可行率 |
| 数学假设 | 本轮记录完整且保留集非空。 |
| 数学结论 | 失败数除以实际调用次数在零与一之间。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.Round.rate`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L181) |
| 适用限制 | 只衡量本轮保留数据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-091"></a>

### LEARN-091 · 失败数严格下降时有限停止

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite stopping under strict failure-count descent |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#training) · §5.2.4 图 5.5 |
| 数学假设 | 从无曲面开始且每个到达的轮次有效，未停止的正失败数逐轮严格下降。 |
| 数学结论 | 存在首个停止轮且替换次数不超过首轮失败数。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.terminates_of_decrease`](../ILeanSafeAutonomyCBF/Learning/FeedbackTraining.lean#L189) |
| 适用限制 | 任意外部学习器不自动满足下降条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-092"></a>

### LEARN-092 · 无曲面回放与原标签一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Baseline replay agrees with the original labels |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#feedback-replay) · §5.2.4 图 5.5 |
| 数学假设 | 给定初态和决策深度，当前无曲面。 |
| 数学结论 | 存在某个调用数的反馈标签等价于原问题存在同号回放。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.feedbackLabel_none_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackReplay.lean#L59) |
| 适用限制 | 标签条件独立于样本筛选。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-093"></a>

### LEARN-093 · 实际求解次数与标签

| 属性 | 内容 |
| --- | --- |
| 英文名称 | QP call count for signed replays |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#feedback-replay) · §5.2.4 图 5.5 |
| 数学假设 | 有完整回放证据。 |
| 数学结论 | 调用数为正且至多等于深度，正标签用满预算。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.feedbackLabel_calls`](../ILeanSafeAutonomyCBF/Learning/FeedbackReplay.lean#L68) |
| 适用限制 | 负标签可提前结束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-094"></a>

### LEARN-094 · 单次反馈标签的精确判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact one-call feedback verdict |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#feedback-replay) · §5.2.4 图 5.5 |
| 数学假设 | 判定深度为一。 |
| 数学结论 | 恰好调用一次，当前问题可行给正号，不可行给负号。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.feedbackLabel_one_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackReplay.lean#L77) |
| 适用限制 | 求解器没有返回不能充当负证据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-095"></a>

### LEARN-095 · 增广正标签沿途的原问题可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Original point feasibility on a positive augmented replay |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#feedback-replay) · §5.2.4 增广重放 |
| 数学假设 | 在当前曲面下获得正标签。 |
| 数学结论 | 有实际保持轨迹且各决策点的原问题均可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.feedbackLabel_original`](../ILeanSafeAutonomyCBF/Learning/FeedbackReplay.lean#L91) |
| 适用限制 | 该轨迹的控制未必是原问题的最优控制。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-096"></a>

### LEARN-096 · 替换学习行时保持增广可行对

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preserving decisions under model replacement |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#feedback-replay) · §5.2.4 补充条件 |
| 数学假设 | 固定原问题，新模型保留旧模型的全部共同学习输入。 |
| 数学结论 | 每个原增广可行对仍可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_mono`](../ILeanSafeAutonomyCBF/Learning/FeedbackReplay.lean#L107) |
| 适用限制 | 仅保留分数符号不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-097"></a>

### LEARN-097 · 有限覆盖下的分数非负性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative scores on a finite cover |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#generalization) · §5.2.5 |
| 数学假设 | 有限样本闭球覆盖目标域，分数在各球上满足 Lipschitz 界，中心分数至少为常数乘半径。 |
| 数学结论 | 目标域内所有状态均被分类器接受。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.score_nonneg_of_cover`](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L39) |
| 适用限制 | 附加充分条件，仅保证分数符号，不保证真实可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-098"></a>

### LEARN-098 · 隐层单元置换保持分数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance under hidden unit permutations |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#generalization) · §5.2.5 |
| 数学假设 | 有限隐层的预激活函数与相应输出权重一起置换，共用激活函数。 |
| 数学结论 | 置换前后的标量输出函数处处相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.hiddenScore_permute`](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L51) |
| 适用限制 | 仅刻画一种参数对称性，不证明训练收敛或分类正确。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-099"></a>

### LEARN-099 · 硬约束裕量保证邻域内单步可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hard row margins certify one-step feasibility on a ball |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#generalization) · §5.2.5 |
| 数学假设 | 中心有一个共同允许输入，各硬约束在固定该输入后满足球内 Lipschitz 界，中心裕量覆盖各自变化上界。 |
| 数学结论 | 闭球内每一点的首个 QP 均可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.hasQPPath_one_of_margin`](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L70) |
| 适用限制 | 附加充分条件，依赖自由 CLF 松弛，不涉及后续最优决策和保持段安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-100"></a>

### LEARN-100 · 有限覆盖排除单步假阳性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Excluding one-step false positives on a finite cover |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#generalization) · §5.2.5 |
| 数学假设 | 有限闭球覆盖目标域，每个球或由分数上界严格拒绝，或由共同允许输入及各硬约束裕量认证。 |
| 数学结论 | 目标域内所有非负分数点的首个 QP 可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.sound_one_of_cover`](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L84) |
| 适用限制 | 附加充分条件，允许假阴性，不保证多步可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-101"></a>

### LEARN-101 · 平移保留最优执行前缀

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Translation preserves optimal replay prefixes |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#translation) · §5.2.5 |
| 数学假设 | 时钟一致，状态平移后动力学与完整点问题相同，保持输入与松弛序列不变。 |
| 数学结论 | 平移前后相同长度的最优前缀与各保持段解条件等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Translation.replaysTo_iff`](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L115) |
| 适用限制 | 需验证物理对称性，仅相对特征相同不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-102"></a>

### LEARN-102 · 平移保留同一执行的正负标签

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Translation preserves both replay labels |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#translation) · §5.2.5 |
| 数学假设 | 时钟、动力学与完整点问题具有平移对称性，平移同一执行记录。 |
| 数学结论 | 任意给定深度和标签值的记录条件双向等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Translation.qpLabel_iff`](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L136) |
| 适用限制 | 负标签仍须在有效前缀后有真实不可行的 QP。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-103"></a>

### LEARN-103 · 平移保留可行路径的存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Translation preserves existence of a feasible QP path |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#translation) · §5.2.5 |
| 数学假设 | 时钟、动力学与完整点问题具有平移对称性，比较相同决策深度。 |
| 数学结论 | 原状态与平移状态存在正标签路径的条件等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Translation.hasQPPath_iff`](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L144) |
| 适用限制 | 存在性不表示所有最优选择均能通过。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-104"></a>

### LEARN-104 · 完整 SP1 执行的平移迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Translation of a complete SP1 execution |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#translation) · §5.2.5 |
| 数学假设 | 原执行求解 SP1，时钟、动力学与完整点问题平移对称，决策总数相同，目标初态平移且通过初始层检查。 |
| 数学结论 | 平移后的状态轨迹与原决策序列求解目标 SP1。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Translation.solves`](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L157) |
| 适用限制 | 不由离散决策推出保持段安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-105"></a>

### LEARN-105 · 相对位置分类器的跨障碍迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transferring a relative-position classifier |
| 来源 | [式 (5.22) 与第 5.2.4–5.2.5 节](Chapter5Coverage.md#translation) · §5.2.5 |
| 数学假设 | 原域拟合真实路径标签，障碍与位置同步平移，其余状态不变，时钟、动力学与完整点问题平移对称。 |
| 数学结论 | 同一相对特征分数在平移后的域上拟合相同深度的真实标签。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Translation.fitsStates`](../ILeanSafeAutonomyCBF/Learning/Generalization.lean#L168) |
| 适用限制 | 只覆盖原域的平移像，不覆盖任意新环境。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 5.2.6 节 · 复合障碍、最优保持窗口与局部陷阱

<a id="learn-106"></a>

### LEARN-106 · 用失败前缀证明复合障碍非规则

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Irregularity from a failed prefix |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#composite) · 定义 5.1 的复合障碍扩展 |
| 数学假设 | 比较域上物理可行，一点可完成全部判定，另一点在正深度内不存在成功回放。 |
| 数学结论 | 同一组约束在比较域上非规则。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.irregularOn_of_prefix`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L54) |
| 适用限制 | 单次求解器报错不能排除其他最优路径。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-107"></a>

### LEARN-107 · 退化为单障碍判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reduction to an isolated obstacle |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#composite) · 定义 5.1 |
| 数学假设 | 保留单个障碍，固定参数、时域和比较域。 |
| 数学结论 | 复合判据等价于全域物理可行且单障碍非规则。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.isolated_irregularOn_iff`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L61) |
| 适用限制 | 未断言各障碍的结果可直接合并。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-108"></a>

### LEARN-108 · 原始完整窗口等价于实际最优前缀

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Baseline windows and optimal prefixes |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#sixty) · 图 5.6 的物理执行 |
| 数学假设 | 没有学习行，指定初态与试验。 |
| 数学结论 | 完整窗口等价于同长度的实际最优回放。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.window_none_iff`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L66) |
| 适用限制 | 零长度仅核对起点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-109"></a>

### LEARN-109 · 从 SP1 提取完整保持窗口

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full window of an SP1 solution |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#sixty) · 式 (5.3) 的执行 |
| 数学假设 | 已有初筛通过且各步最优、逐段满足动力学的 SP1 试验。 |
| 数学结论 | 得到以指定初态开始的全部保持段。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Solves.window`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L71) |
| 适用限制 | 安全性仍需沿段证明。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-110"></a>

### LEARN-110 · 学习行保留整条最优轨迹的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Retention of an optimal window |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#learned-robot) · 式 (5.22) 的多步比较 |
| 数学假设 | 固定原始最优窗口和学习模型，目标不变。 |
| 数学结论 | 同一试验在增广问题下仍为最优窗口当且仅当每步选定的输入都通过共同学习行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Window.retained_iff`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L76) |
| 适用限制 | 其他轨迹是否可行须另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-111"></a>

### LEARN-111 · 从完整执行得到正标签

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive label of a complete window |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#sixty) · 图 5.6 的判定深度 |
| 数学假设 | 原始或增广问题有正长度的完整最优窗口。 |
| 数学结论 | 按给定深度调用并得到正标签。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Window.label`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L85) |
| 适用限制 | 反向缺少末次最优解和最后一个保持段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-112"></a>

### LEARN-112 · 保留平衡输入时静止最优性延续

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preserving a stationary optimum under augmentation |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#learned-robot) · 图 5.8 的补充条件 |
| 数学假设 | 原始问题的最优物理输入唯一并保持静止，学习行准许该输入。 |
| 数学结论 | 增广问题仍强制同一平衡输入。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Stationary.augment`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L92) |
| 适用限制 | 删除平衡输入后仍须另查可行与进展。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-113"></a>

### LEARN-113 · 平衡决策给出任意长度最优窗口

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Stationary windows of arbitrary length |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#trap) · 局部陷阱 |
| 数学假设 | 平衡决策在各采样时刻最优，全部最优解使用同一物理输入。 |
| 数学结论 | 常值状态与重复决策满足全部闭区间的最优保持条件。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Stationary.window`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L102) |
| 适用限制 | 尚未要求目标与平衡状态不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-114"></a>

### LEARN-114 · 静止执行可获得任意正深度的正标签

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive labels at a stationary optimum |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#trap) · 局部陷阱 |
| 数学假设 | 静止最优性成立且深度为正。 |
| 数学结论 | 实际调用次数等于深度且标签为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Stationary.label`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L111) |
| 适用限制 | 正标签未度量目标进展。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-115"></a>

### LEARN-115 · 所有最优保持轨迹在平衡点静止

| 属性 | 内容 |
| --- | --- |
| 英文名称 | All optimal holds remain at equilibrium |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#trap) · 局部陷阱 |
| 数学假设 | 同一问题具有静止最优性，给定从该点出发的完整最优窗口。 |
| 数学结论 | 从首点到末点的每个实数时刻状态均等于起点。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Stationary.fixed`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L117) |
| 适用限制 | 使用常输入解唯一性，对非最优控制无此结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-116"></a>

### LEARN-116 · 有限时域内命中目标的充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Target hit with a progress budget |
| 来源 | [第 5.2.6 节](Chapter5Coverage.md#trap) · 进展条件 |
| 数学假设 | 完整窗口存在，终值非负，未命中时每步下降至少正量，初值除以该正量严格小于步数。 |
| 数学结论 | 至迟在最后一个采样时刻命中目标集。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Window.hits_of_progress`](../ILeanSafeAutonomyCBF/Learning/Horizon.lean#L140) |
| 适用限制 | 逐步下降须另证，未保证命中后保持。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-117"></a>

### LEARN-117 · 回放规则保留原记录

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forgetting the selection rule |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 给定符合输入规则的回放记录。 |
| 数学结论 | 原始反馈谓词接受同一模型、起点、符号和调用数。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.ReplayLabel.feedbackLabel`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L69) |
| 适用限制 | 反向需有与该规则相容的最优前缀。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-118"></a>

### LEARN-118 · 不限制选解时恢复反馈记录

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unrestricted replay equivalence |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 固定问题、模型、深度、起点和记录值，允许所有物理输入。 |
| 数学结论 | 新回放谓词与原 feedbackLabel 等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.replayLabel_any_iff`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L75) |
| 适用限制 | 不保证存在记录或符号唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-119"></a>

### LEARN-119 · 固定选择器确定物理输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A fixed selector determines the input |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 给定由采样编号及当前状态决定的物理输入函数。 |
| 数学结论 | 固定选择器满足可达前缀上的物理输入唯一条件。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.uniqueReplayInputs_useInput`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L83) |
| 适用限制 | 该函数未必给出最优控制，也未必存在保持解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-120"></a>

### LEARN-120 · 两条回放在共同区间上一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Agreement on the common time interval |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 同一初态和规则，满足 UniqueReplayInputs，两条实际前缀都到达第 i 个时刻且 i<n。 |
| 数学结论 | 从初时刻到第 i 个时刻的整个闭区间上，两状态函数相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.UniqueReplayInputs.eqOn`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L94) |
| 适用限制 | 只断言公共前缀，未要求松弛量相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-121"></a>

### LEARN-121 · 按同一规则记录的符号和调用数唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique sign and query count under a rule |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 两个回放记录使用同一问题、参数、深度、旧模型、起点和规则，规则下实际输入唯一。 |
| 数学结论 | 两条记录符号相同且调用数相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.ReplayLabel.unique`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L129) |
| 适用限制 | 只比较已有记录，不断言存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-122"></a>

### LEARN-122 · 原反馈标签的跨回放唯一性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique unrestricted feedback verdict |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 同一起点上有两条真实反馈记录，在不限制选解时仍满足物理输入唯一性。 |
| 数学结论 | 两条 feedbackLabel 的符号和实际调用次数分别相同。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.feedbackLabel_unique`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L151) |
| 适用限制 | 可用于原始或增广问题，不要求整个决策对唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-123"></a>

### LEARN-123 · 负回放排除所有正路径

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A negative replay excludes positive paths |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 基线问题存在一条负 QPLabel，可达前缀的最优物理输入唯一。 |
| 数学结论 | 同一深度及初态不满足 HasQPPath。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.QPLabel.not_hasQPPath`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L158) |
| 适用限制 | 比同一试验互斥多用输入唯一性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-124"></a>

### LEARN-124 · 同批重复初态的记录一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Repeated states agree in a recorded batch |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 两条保留记录状态相同，协议的标签蕴含同一规则下的回放，且此初态满足输入唯一条件。 |
| 数学结论 | 两个编号的符号相同，调用次数相同。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.recorded_agree`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L167) |
| 适用限制 | 不涉及跨轮换模型或不同深度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-125"></a>

### LEARN-125 · 紧输入集上的回放延拓条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuation from compact inputs |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 输入集紧，代价函数连续，每个可达非末次决策的实际最优输入均有完整常输入保持解。 |
| 数学结论 | 不限制选解时满足 CanAdvance。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.canAdvance_of_compact`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L222) |
| 适用限制 | 紧性与连续性只解决取优，保持解需另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-126"></a>

### LEARN-126 · 正深度的回放记录存在

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence at positive depth |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 判定深度为正且可达可行前缀满足 CanAdvance。 |
| 数学结论 | 存在一个符号和调用数，给出规则下的有效回放。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.CanAdvance.exists_label`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L239) |
| 适用限制 | 终次只查可行性，结论允许负记录。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-127"></a>

### LEARN-127 · 回放记录的存在唯一性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a unique recorded outcome |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 正深度、同一规则下的 CanAdvance 与 UniqueReplayInputs。 |
| 数学结论 | 存在唯一的整数符号和自然数调用数对满足 ReplayLabel。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.CanAdvance.existsUnique`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L261) |
| 适用限制 | 不承诺记录为正或完整执行安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-128"></a>

### LEARN-128 · 负记录与不存在正路径的等价条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Negative record versus no positive path |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 原始问题、正深度、不限制选解，满足前缀延拓与物理输入唯一条件。 |
| 数学结论 | 存在负 QPLabel 当且仅当不存在正路径。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.negative_iff_not_hasQPPath`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L270) |
| 适用限制 | 撤去延拓保证时，可能完全缺少记录。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-129"></a>

### LEARN-129 · 单条记录与存在选择器的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A policy witnesses each recorded replay |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 指定一条待判定的原反馈记录及其模型、初态和深度。 |
| 数学结论 | feedbackLabel 当且仅当存在一个选择器使该记录成立。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.feedbackLabel_iff_exists_pick`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L285) |
| 适用限制 | 每条记录可以选不同函数，不能交换全称和存在量词。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-130"></a>

### LEARN-130 · 存在正路径与所有已有记录为正

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existential success and unanimous recorded success |
| 来源 | [第 5 章 P1-01](Chapter5Coverage.md#replay-choice) · §5.2.3–5.2.4 的项目补充 |
| 数学假设 | 原始问题，可达前缀上所有最优物理输入唯一。 |
| 数学结论 | HasQPPath 等价于记录集合非空且每条记录都为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.hasQPPath_iff_all_positive`](../ILeanSafeAutonomyCBF/Learning/ReplayChoice.lean#L296) |
| 适用限制 | 保留非空条件，未断言所有求解器都能产生记录。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-131"></a>

### LEARN-131 · 允许单步采样的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One-call depth and regularity |
| 来源 | [第 5 章 P1-02](Chapter5Coverage.md#regular-depth) · 定义 5.1 与 §5.2.3 的项目补充 |
| 数学假设 | 固定参数、障碍与比较域，采用 §5.2.3 的两支采样规则。 |
| 数学结论 | 允许深度 1 当且仅当该障碍在比较域上规则。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.labelDepth_one_iff`](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean#L32) |
| 适用限制 | 允许采样并不保证预测准确，见反例 103。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-132"></a>

### LEARN-132 · 完整窗口通过蕴含首步通过

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A positive window passes its first test |
| 来源 | [第 5 章 P1-02](Chapter5Coverage.md#regular-depth) · 定义 5.1 与 §5.2.3 的项目补充 |
| 数学假设 | 存在深度 n 的正回放，且 n 为正。 |
| 数学结论 | 同一起点存在单步正记录。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.HasQPPath.one`](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean#L37) |
| 适用限制 | 适用于任意障碍族，无需规则性，反向一般不成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-133"></a>

### LEARN-133 · 无假阳性与单步可靠等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One-step reliability and absence of false positives |
| 来源 | [第 5 章 P1-02](Chapter5Coverage.md#regular-depth) · 定义 5.1 与 §5.2.3 的项目补充 |
| 数学假设 | 完整窗口深度为正，比较同一孤立障碍。 |
| 数学结论 | 全域单步可靠当且仅当每个首步通过的起点都通过完整窗口。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.oneStepReliable_iff_no_false_positive`](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean#L42) |
| 适用限制 | 只比较正路径的存在性，不推出所有选解均成功。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-134"></a>

### LEARN-134 · 由完整正见证推出单步可靠

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A full witness certifies the shortcut |
| 来源 | [第 5 章 P1-02](Chapter5Coverage.md#regular-depth) · 定义 5.1 与 §5.2.3 的项目补充 |
| 数学假设 | 障碍在给定域上规则，并有域内起点通过完整窗口。 |
| 数学结论 | 全域单步判定与完整判定等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.IsRegularObstacle.oneStepReliable_of_witness`](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean#L48) |
| 适用限制 | 单有物理 OCP 可行见证不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-135"></a>

### LEARN-135 · 规则障碍下单步判定可靠的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact one-step criterion on a regular domain |
| 来源 | [第 5 章 P1-02](Chapter5Coverage.md#regular-depth) · 定义 5.1 与 §5.2.3 的项目补充 |
| 数学假设 | 比较域非空、完整深度为正、同一孤立障碍的完整判定不随域内起点变化。 |
| 数学结论 | 单步可靠当且仅当域内存在完整正见证，或全域首步均不通过。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.IsRegularObstacle.oneStepReliable_iff`](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean#L55) |
| 适用限制 | 规则性采用存在最优回放的语义，物理可行域由调用者另核。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-136"></a>

### LEARN-136 · 规则障碍下单步误判的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact failure criterion on a regular domain |
| 来源 | [第 5 章 P1-02](Chapter5Coverage.md#regular-depth) · 定义 5.1 与 §5.2.3 的项目补充 |
| 数学假设 | 固定参数、同一孤立障碍及非空规则域。 |
| 数学结论 | 单步不可靠当且仅当某点首步通过且全域无完整正见证。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.IsRegularObstacle.not_oneStepReliable_iff`](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean#L71) |
| 适用限制 | 不存在正见证本身不保证有负记录。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-137"></a>

### LEARN-137 · 首步通过点上的可靠性检验

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A passing start decides domain-wide reliability |
| 来源 | [第 5 章 P1-02](Chapter5Coverage.md#regular-depth) · 定义 5.1 与 §5.2.3 的项目补充 |
| 数学假设 | 障碍在比较域上规则，给定域内一个首步通过的起点。 |
| 数学结论 | 全域单步可靠当且仅当该起点也通过完整窗口。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.IsRegularObstacle.oneStepReliable_iff_of_one`](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean#L80) |
| 适用限制 | 不能把任意首步失败点用作此检验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-138"></a>

### LEARN-138 · 可靠判定下的真实负记录

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Actual negative trial under a reliable shortcut |
| 来源 | [第 5 章 P1-02](Chapter5Coverage.md#regular-depth) · 定义 5.1 与 §5.2.3 的项目补充 |
| 数学假设 | 域内单步可靠，起点属于该域，深度为正，孤立问题满足可延拓与物理输入唯一条件。 |
| 数学结论 | 存在完整深度的负记录当且仅当首个点问题不可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.OneStepReliable.negative_iff`](../ILeanSafeAutonomyCBF/Learning/RegularDepth.lean#L87) |
| 适用限制 | 仅适用于未增广且不限制选解的记录，不断言实际调用次数等于窗口长度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-139"></a>

### LEARN-139 · 从真实反馈回放得到统一深度的调用条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common-depth accounting from feedback records |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 深度 H 为正，保留集每条记录均由固定的原始或增广反馈问题给出。 |
| 数学结论 | 每条调用数介于 1 和 H，正标签的调用数等于 H。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.atDepth_of_feedbackLabel`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L40) |
| 适用限制 | 不限制障碍的索引类型，抽样完整性另由协议保证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-140"></a>

### LEARN-140 · 统一深度下调用总数的上下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sharp bounds on the total query count |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 批次满足统一深度 H 的调用条件，N 为保留数，F 为失败数，Q 为总调用数。 |
| 数学结论 | HN ≤ Q+(H−1)F 且 Q ≤ HN。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.AtDepth.call_bounds`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L71) |
| 适用限制 | 用加法表达下界，避免自然数截断减法。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-141"></a>

### LEARN-141 · 调用总数达到下界的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality at the minimum query count |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 统一正深度 H，非失败记录用满调用预算。 |
| 数学结论 | HN=Q+(H−1)F 当且仅当每条失败记录都只调用一次。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.AtDepth.calls_min_iff`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L80) |
| 适用限制 | 无失败时对失败行的全称量词自动成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-142"></a>

### LEARN-142 · 调用总数达到上界的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality at the maximum query count |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 保留记录满足统一深度 H 的调用条件。 |
| 数学结论 | Q=HN 当且仅当所有失败记录都用满 H 次。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.AtDepth.calls_max_iff`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L101) |
| 适用限制 | 包括没有失败的批次。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-143"></a>

### LEARN-143 · 调用数与保留数相等的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | When query and sample counts coincide |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 批次满足统一深度 H 的调用条件。 |
| 数学结论 | Q=N 当且仅当每条保留记录只调用一次。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.AtDepth.calls_eq_rows_iff`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L113) |
| 适用限制 | 深度可以大于一，例如全批在第一次失败。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-144"></a>

### LEARN-144 · 两种失败率相等的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality of the two failure rates |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 同一批次两种失败率 r=F/Q、f=F/N 均有定义。 |
| 数学结论 | r=f 当且仅当 F=0 或 Q=N。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.rates_eq_iff`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L120) |
| 适用限制 | 此式不要求统一判定深度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-145"></a>

### LEARN-145 · 调用失败率与保留样本失败率的精确界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sharp conversion between call and sample failure rates |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 统一正深度 H，同一非空批次的两种失败率 r、f 均有定义。 |
| 数学结论 | Hr/(1+(H−1)r) ≤ f ≤ min(1,Hr)。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.AtDepth.rate_bounds`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L160) |
| 适用限制 | 只约束保留集的经验失败率，不提供总体概率保证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-146"></a>

### LEARN-146 · 样本失败率达到下界的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality at the lower rate bound |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 统一正深度且两种失败率均有定义。 |
| 数学结论 | Hr/(1+(H−1)r)=f 当且仅当所有失败都在第一次发生。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.AtDepth.lower_eq_iff`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L171) |
| 适用限制 | 无失败时也取等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-147"></a>

### LEARN-147 · 未截断上界的取等条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality at the uncapped upper rate bound |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 统一正深度且两种失败率均有定义。 |
| 数学结论 | f=Hr 当且仅当所有失败都在第 H 次发生。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.AtDepth.full_eq_iff`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L184) |
| 适用限制 | 截断到 1 后还有其他取等情形。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-148"></a>

### LEARN-148 · 截断上界的取等条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality at the capped upper rate bound |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 统一正深度且两种失败率均有定义。 |
| 数学结论 | f=min(1,Hr) 当且仅当全批保留样本均失败，或所有失败都在第 H 次发生。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.AtDepth.upper_eq_iff`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L196) |
| 适用限制 | 全批失败可以包含提前停止的记录。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-149"></a>

### LEARN-149 · 按深度修正停止阈值的充分保证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Depth-adjusted strict stopping guarantee |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 统一正深度 H，样本失败率 f 有定义，按原规则以 δ/H 严格达标。 |
| 数学结论 | 保留样本失败率 f 严格小于 δ。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.AtDepth.sample_lt_of_stops`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L213) |
| 适用限制 | 该固定阈值可能保守，首轮停止时未必存在模型。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-150"></a>

### LEARN-150 · 按实际调用数换算阈值的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact stopping threshold from observed counts |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 样本失败率 f 有定义，Q 为正，阈值依赖同一批次的 N 与 Q。 |
| 数学结论 | 以 δN/Q 作严格停止阈值当且仅当 f 小于 δ。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Batch.stops_rescaled_iff`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L222) |
| 适用限制 | 允许不同深度，计数完成后才能换算。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-151"></a>

### LEARN-151 · 退样编号与筛选条件的对应

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Rejected draws and the admission predicate |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 批次按当前协议和旧模型完整记录，编号具有可判等性。 |
| 数学结论 | 一个编号在抽样池与保留集的差集中，当且仅当已抽到且未通过筛选。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.Recorded.rejected_iff`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L256) |
| 适用限制 | 未通过筛选的样本不记作 QP 失败。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-152"></a>

### LEARN-152 · 停止统计报告的计数与分母

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Counts and denominators in a stopping report |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 真实记录完整、保留集非空、满足统一深度调用条件，编号具有可判等性。 |
| 数学结论 | 报告给出抽样、退样、保留、失败、调用、深度与两种失败率，退样数加保留数等于抽样数。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.Recorded.report_spec`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L263) |
| 适用限制 | 深度一致性来自外部证据，生成报告本身不核验回放。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-153"></a>

### LEARN-153 · 首停时当前模型存在的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Model availability at the first stop |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 协议从无模型开始，发生 n 次替换后首次停止。 |
| 数学结论 | 当前模型存在当且仅当 n 为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.Run.has_model_iff`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L280) |
| 适用限制 | 不对终止轮后未用的模型值作断言。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-154"></a>

### LEARN-154 · 首停时模型存在与样本目标的联合保证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A model and a terminal sample-rate guarantee |
| 来源 | [第 5 章 P1-03](Chapter5Coverage.md#stopping-rate) · §5.2.4 图 5.5 的项目补充 |
| 数学假设 | 已发生至少一次模型替换，终止批次满足统一正深度 H，协议阈值不超过 δ/H。 |
| 数学结论 | 首停时当前模型存在且终止批次的保留样本失败率严格小于 δ。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.Run.model_and_sample`](../ILeanSafeAutonomyCBF/Learning/StoppingRate.lean#L291) |
| 适用限制 | 未证明必停、模型泛化或域外安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-155"></a>

### LEARN-155 · 由速度与行变化界得到采样裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hold margin from speed and row sensitivity |
| 来源 | [第 5 章 P1-04](Chapter5Coverage.md#augmented-hold) · 式 (5.22) 的项目补充 |
| 数学假设 | 闭段内相对起点的位移不超过 V 倍经过时间，行损失受时间系数 A 和状态系数 B 控制，三系数非负。 |
| 数学结论 | 起点残差至少为 (A+BV)Δ 时，该行满足保持裕量。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.holdMargin_of_speed`](../ILeanSafeAutonomyCBF/Learning/AugmentedHold.lean#L62) |
| 适用限制 | 沿实际输入估计，允许等号。固定损失上界可能保守。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-156"></a>

### LEARN-156 · 学习行在整个保持段成立

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Learned rows along a held input |
| 来源 | [第 5 章 P1-04](Chapter5Coverage.md#augmented-hold) · 式 (5.22) 的项目补充 |
| 数学假设 | 当前输入在允许集内，沿同一状态轨迹有两组保持裕量。 |
| 数学结论 | 每个闭段时刻，当前输入都属于全部学习行的共同输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.HoldMargins.learned_on`](../ILeanSafeAutonomyCBF/Learning/AugmentedHold.lean#L89) |
| 适用限制 | 此步只用学习行的裕量。核心保持另需初值和正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-157"></a>

### LEARN-157 · 保持段上物理高阶安全集的保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical high-order safety on a hold |
| 来源 | [第 5 章 P1-04](Chapter5Coverage.md#augmented-hold) · 式 (5.22) 的项目补充 |
| 数学假设 | 步号在时域内，物理高阶初值与正则性成立，允许输入产生实际闭段解，具有两组裕量。 |
| 数学结论 | 指定障碍的物理高阶条件在整个闭段成立。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.HoldMargins.physical_on`](../ILeanSafeAutonomyCBF/Learning/AugmentedHold.lean#L95) |
| 适用限制 | 只使用物理行的裕量，无需原始问题的最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-158"></a>

### LEARN-158 · 由保持裕量得到后继增广可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Successor feasibility from hold margins |
| 来源 | [第 5 章 P1-04](Chapter5Coverage.md#augmented-hold) · 式 (5.22) 的项目补充 |
| 数学假设 | 初始时刻非负，当前段下标 i < N（N 为计划步数），段首状态在学习核心内，分类器正则，允许输入有实际解和保持裕量，从第 0 至第 N 拍，每个核心状态都有共同输入见证。 |
| 数学结论 | 段末状态在核心内且下一次增广问题可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.HoldMargins.next`](../ILeanSafeAutonomyCBF/Learning/AugmentedHold.lean#L114) |
| 适用限制 | 下一次可重新选取控制。未执行下一段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-159"></a>

### LEARN-159 · 给定增广最优窗口的安全证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Certifying an executed augmented window |
| 来源 | [第 5 章 P1-04](Chapter5Coverage.md#augmented-hold) · 式 (5.22) 的项目补充 |
| 数学假设 | 给定完整最优窗口和逐段裕量，时间起点非负，双重初值和正则性成立，核心有共同输入，输入集紧且代价函数 C 连续。 |
| 数学结论 | 物理安全和核心隶属在整个闭时域成立，含终点的每个采样点均可行且存在最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Window.certify`](../ILeanSafeAutonomyCBF/Learning/AugmentedHold.lean#L126) |
| 适用限制 | 需要已执行窗口。存在性另见 LEARN-163。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-160"></a>

### LEARN-160 · 任意增广最优前缀的终点可解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment after any optimal prefix |
| 来源 | [第 5 章 P1-04](Chapter5Coverage.md#augmented-hold) · 式 (5.22) 的项目补充 |
| 数学假设 | 前缀不超过时域，初始时刻非负，初态在初始域与正则学习核心内，核心有共同见证，输入集紧、C 连续，各步满足局部延拓条件。 |
| 数学结论 | 前缀终点落在相应域与核心内，当前增广问题可行且最优值可达。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Window.next_of_advance`](../ILeanSafeAutonomyCBF/Learning/AugmentedHold.lean#L190) |
| 适用限制 | 允许并列最优。物理安全还需要物理初值和正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-161"></a>

### LEARN-161 · 任意完整增广最优窗口的安全保证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety of every complete optimal window |
| 来源 | [第 5 章 P1-04](Chapter5Coverage.md#augmented-hold) · 式 (5.22) 的项目补充 |
| 数学假设 | 给定完整窗口，起始时刻非负，双重初值与正则性成立，初态在指定域内，核心有共同输入，输入集紧、C 连续，对任意最优选择可局部安全延拓。 |
| 数学结论 | 该窗口在整个闭时域物理安全且保持学习核心，所有采样点均可行并有最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Window.certify_of_advance`](../ILeanSafeAutonomyCBF/Learning/AugmentedHold.lean#L203) |
| 适用限制 | 无需最优决策唯一。延拓必须覆盖每种最优选择。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-162"></a>

### LEARN-162 · 从局部延拓构造增广回放进展条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Progress for augmented replays |
| 来源 | [第 5 章 P1-04](Chapter5Coverage.md#augmented-hold) · 式 (5.22) 的项目补充 |
| 数学假设 | 起始时刻非负，初态属于指定域与正则学习核心，核心有共同输入，输入集紧、C 连续，每个最优选择都可局部安全延拓。 |
| 数学结论 | N+1 次查询预算下满足增广回放的逐步进展条件。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.canAdvance_augmented`](../ILeanSafeAutonomyCBF/Learning/AugmentedHold.lean#L212) |
| 适用限制 | 查询预算包含终点，终点后不要求再执行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-163"></a>

### LEARN-163 · 存在有限多步递归可行且采样间安全的增广执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a recursively feasible and safe augmented execution |
| 来源 | [第 5 章 P1-04](Chapter5Coverage.md#augmented-hold) · 式 (5.22) 的项目补充 |
| 数学假设 | 时间起点非负，初态在指定域内并通过双重初值，学习核心正则且有共同输入，输入集紧、C 连续，指定域与学习核心交集上每个全局最优决策均可安全延拓一段，每条完整窗口满足物理正则性。 |
| 数学结论 | 存在 N 段实际最优执行，闭时域物理安全并保持学习核心，N+1 个采样点均可行且最优值可达。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.exists_augmented_safe`](../ILeanSafeAutonomyCBF/Learning/AugmentedHold.lean#L225) |
| 适用限制 | 包括零步情形，不推出无限时域可解或训练模型泛化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-164"></a>

### LEARN-164 · 首触评分缺失排除局部实现

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Missing score rules out a local realization |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 指定观测在参考参数处没有评分。 |
| 数学结论 | 任何实值函数均不能在此处局部实现该评分。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.not_realizesNear`](../ILeanSafeAutonomyCBF/Learning/ScoreDerivative.lean#L36) |
| 适用限制 | 试验成功与首触存在是两项独立条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-165"></a>

### LEARN-165 · 局部真实评分的一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local equality of true score realizations |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 两个函数在同一参数的邻域内均给出同一指定观测的首触评分。 |
| 数学结论 | 两个函数在该参数附近相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.RealizesNear.eventuallyEq`](../ILeanSafeAutonomyCBF/Learning/ScoreDerivative.lean#L42) |
| 适用限制 | 单点同值或不同观测下的同值均不足以推出此结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-166"></a>

### LEARN-166 · 局部实现的可微性等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Differentiability of equivalent score realizations |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 同一观测的两个局部实现，参数空间是实赋范空间。 |
| 数学结论 | 一方在该点可微当且仅当另一方可微。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.RealizesNear.differentiableAt_iff`](../ILeanSafeAutonomyCBF/Learning/ScoreDerivative.lean#L47) |
| 适用限制 | 两个实现须在参考点的某个邻域内符合相同观测。可微性只在参考点按整个参数空间判定，不要求邻域内处处可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-167"></a>

### LEARN-167 · 局部实现的导数算子相等

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality of derivative operators for local realizations |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 同一观测的两个局部实现。 |
| 数学结论 | 两者的 fderiv 算子在参考参数处相同。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.RealizesNear.fderiv_eq`](../ILeanSafeAutonomyCBF/Learning/ScoreDerivative.lean#L53) |
| 适用限制 | 仅有算子取值不能证明可微，使用斜率时还须提供可微性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-168"></a>

### LEARN-168 · 真实评分的导数传递

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of a certified score derivative |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 两个函数局部实现同一评分，第二个函数在参考点具有给定的 Fréchet 导数。 |
| 数学结论 | 第一个函数在该点具有相同的导数。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.RealizesNear.hasFDerivAt`](../ILeanSafeAutonomyCBF/Learning/ScoreDerivative.lean#L58) |
| 适用限制 | 需要实际导数证据，不能只比较函数值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-169"></a>

### LEARN-169 · 精确方向最优化与局部实现无关

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact guided minimization for the same score |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 分类器、扩展增益、方向域与候选方向相同，两个目标均局部实现该评分。 |
| 数学结论 | 式 (5.12) 的精确最优性对两个目标等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.RealizesNear.exactGuided_iff`](../ILeanSafeAutonomyCBF/Learning/ScoreDerivative.lean#L64) |
| 适用限制 | 没有保证最优方向存在或有限步必下降。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-170"></a>

### LEARN-170 · 沿参数流的真实评分导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Measured score derivative along a parameter flow |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 同一评分的两个局部实现，已知其一的导数 L 和满足式 (5.9) 的搜索轨迹。 |
| 数学结论 | 另一实现沿搜索时间的区间内导数为 L 作用于该时刻的速度。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.RealizesNear.along_flow`](../ILeanSafeAutonomyCBF/Learning/ScoreDerivative.lean#L71) |
| 适用限制 | 搜索时间可取单侧端点，评分的参数导数仍要求局部证据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-171"></a>

### LEARN-171 · 网格首次激活索引局部固定

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local stability of the first grid index |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 邻域内窗口为同一有限严格递增网格，指定索引持续取等，更早各行在参考参数非零且关于参数连续。 |
| 数学结论 | 该索引在邻域内始终是最早的取等索引。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.first_grid`](../ILeanSafeAutonomyCBF/Learning/ScoreDerivative.lean#L82) |
| 适用限制 | 前序行连续并不保证指定行持续取等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-172"></a>

### LEARN-172 · 固定网格首触给出真实评分

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Score realization on a stable grid branch |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 网格局部固定且严格递增，指定行持续取等，所有更早行在参考参数连续且非零。 |
| 数学结论 | 指定采样时刻的障碍余量函数局部实现真实评分。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Offline.realizesNear_grid`](../ILeanSafeAutonomyCBF/Learning/ScoreDerivative.lean#L100) |
| 适用限制 | 还须证明该余量关于参数可微才能用于梯度计算。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-173"></a>

### LEARN-173 · 通过紧前缀排除更早激活

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Excluding earlier zeros on compact prefixes |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 基准首触已知，邻近窗口有统一下界，基准窗口覆盖先前时段，残差在此前缀上沿基准参数联合连续。 |
| 数学结论 | 对每个早于首触的固定截点，参数充分接近时，窗口中截至该点都没有零点。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Observation.EarlierFree.of_compact_prefix`](../ILeanSafeAutonomyCBF/Learning/TransverseEvent.lean#L42) |
| 适用限制 | 邻域可随截点变化。跨越不连续切换点时可直接验证 EarlierFree。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-174"></a>

### LEARN-174 · 横截首触的可微时间分支

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Differentiable first-hit time at a transverse zero |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 单个实参数，残差在 (p,t*) 为零，且该点位于联合窗口 {(q,s) ∣ s ∈ W(q)} 的内部。残差在该点关于参数和时间联合严格可微，时间偏导非零，满足更早零点排除条件。 |
| 数学结论 | 存在局部真实首触时刻分支，在参考点的导数为 −Rₚ/Rₜ。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Observation.Transverse.first_branch`](../ILeanSafeAutonomyCBF/Learning/TransverseEvent.lean#L72) |
| 适用限制 | 结论限于基准参数处，不覆盖边界或非横截触点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-175"></a>

### LEARN-175 · 横截首触的真实评分导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Actual score derivative at a transverse first hit |
| 来源 | [第 5 章 P2-01](Chapter5Coverage.md#score-derivative) · 式 (5.2)、(5.5)–(5.6)、(5.11)–(5.12) 的项目补充 |
| 数学假设 | 横截首触条件成立，障碍余量关于实参数和时间在事件点有 Fréchet 导数 M′。 |
| 数学结论 | 存在局部真实评分分支，其基准点导数为 M′(1,−Rₚ/Rₜ)。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Observation.Transverse.score_branch`](../ILeanSafeAutonomyCBF/Learning/TransverseEvent.lean#L101) |
| 适用限制 | 评分只描述选定观测，不代表未来可行输入集大小。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-176"></a>

### LEARN-176 · 完整前缀等价于原在线求解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full prefix and SP1 solution |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 取已执行段数等于原决策步数。 |
| 数学结论 | 合法前缀与原 Solves 等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.legalPrefix_full_iff`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L94) |
| 适用限制 | 均未强制终点目标或评分。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-177"></a>

### LEARN-177 · 必要决策处无解排除本记录

| 属性 | 内容 |
| --- | --- |
| 英文名称 | QP failure excludes the recorded solution |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 合法前缀后仍需决策且原 QP 不可行。 |
| 数学结论 | 同一记录不能满足完整求解。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.QPFailure.not_solves`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L99) |
| 适用限制 | 不同最优选择可能产生另一条轨迹。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-178"></a>

### LEARN-178 · 无解处无共同输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | No common input at the failed decision |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 已取得合法前缀上的 QPFailure。 |
| 数学结论 | 该状态不存在同时满足全部硬约束的允许输入。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.QPFailure.no_common_input`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L103) |
| 适用限制 | 只涉及该采样时刻及状态。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-179"></a>

### LEARN-179 · 回放诊断存在

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a replay diagnosis |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 固定试验、长度、目标、观测方式和参数。 |
| 数学结论 | 存在一个诊断结果。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.diagnosis_exists`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L108) |
| 适用限制 | 按数学命题分类，不提供数值判定程序。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-180"></a>

### LEARN-180 · 回放诊断唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of a replay diagnosis |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 同一记录及同一检查设置有两个诊断。 |
| 数学结论 | 两个结果相等，含评分数值。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Diagnosis.unique`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L177) |
| 适用限制 | 允许不同记录得到不同结果。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-181"></a>

### LEARN-181 · QP 无解标签的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact infeasibility diagnosis |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 按指定参数、试验和完成段数诊断。 |
| 数学结论 | QP 无解标签等价于完整的 QPFailure 证据。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.diagnosis_qp_iff`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L182) |
| 适用限制 | 下一决策必须仍在时域内。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-182"></a>

### LEARN-182 · 带分回放与已验点等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Scored diagnosis and verified point |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 固定回放及评分值 d。 |
| 数学结论 | 带分诊断等价于原离线问题对参数与评分对的验证。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.diagnosis_scored_iff`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L191) |
| 适用限制 | 前缀分数单独不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-183"></a>

### LEARN-183 · 成功但无评分的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unscored success characterization |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 使用相同的目标与评分窗口。 |
| 数学结论 | 无分诊断等价于通过筛选和回放且不存在评分。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.diagnosis_noScore_iff`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L200) |
| 适用限制 | 不推导下一 QP 不可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-184"></a>

### LEARN-184 · 筛选内回放失败的分类

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Classification of screened replay failures |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 按原离线定义判定参数。 |
| 数学结论 | 域内且回放失败当且仅当出现六类失败之一。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.diagnosis_failed_iff`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L235) |
| 适用限制 | 只有其中一种给出 QP 无解证据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-185"></a>

### LEARN-185 · 筛选内回放成功的分类

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Classification of screened replay successes |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 按原离线定义判定参数。 |
| 数学结论 | 域内且成功等价于无评分成功或存在带分诊断。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.diagnosis_success_iff`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L248) |
| 适用限制 | 有分时仍须比较历史评分。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-186"></a>

### LEARN-186 · 导向失败与回退门槛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Replay gate for a box retry |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 在给定引导候选上检查原筛选与回放。 |
| 数学结论 | 未通过当且仅当越域或出现六种回放失败之一。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.retry_iff`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L267) |
| 适用限制 | 只说明允许回退的条件，不保证盒最小元存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-187"></a>

### LEARN-187 · 有效扰动的真实回放

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Secant from a scored replay |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 取原在线问题的离线观测，指定轴与扰动。 |
| 数学结论 | 割线等价于非零扰动、扰动点的带分回放和准确差商。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.secant_iff_scored`](../ILeanSafeAutonomyCBF/Learning/ReplayDiagnosis.lean#L284) |
| 适用限制 | 当前点的验证须另给。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-188"></a>

### LEARN-188 · 缺失估计的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Absent estimate characterization |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 本轮估计满足 UsesSecants。 |
| 数学结论 | 估计缺失当且仅当所有记录的坐标割线都不可用。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.UsesSecants.none_iff`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L24) |
| 适用限制 | 缺失与实测零向量分开。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-189"></a>

### LEARN-189 · 部分有效的坐标证据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Measured and zero-filled components |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 本轮满足割线契约并返回线性泛函。 |
| 数学结论 | 至少一轴实测，每轴实测或不可测且补零。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.UsesSecants.components`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L32) |
| 适用限制 | 不表示补零坐标的真实导数为零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-190"></a>

### LEARN-190 · 有效割线全零与停止

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Flat estimate on separating axes |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 有估计，遵守割线契约，给定轴族能区分线性泛函。 |
| 数学结论 | 估计为零当且仅当每条可用割线都为零。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.UsesSecants.flat_iff`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L44) |
| 适用限制 | 不保证目标驻点或最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-191"></a>

### LEARN-191 · 最终候选的拒绝判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact rejection test |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 指定当前参数评分对及最终候选。 |
| 数学结论 | 四种拒绝证据等价于没有可通过复验且分数不增的更新。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.rejection_iff`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L69) |
| 适用限制 | 同分且已验的候选可接受。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-192"></a>

### LEARN-192 · 两种提案与旧接口等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Branchwise characterization of proposals |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 固定估计、预算和参数对。 |
| 数学结论 | 导向或去分类器回退的分支证据等价于旧提案关系。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.checkedProposal_iff`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L105) |
| 适用限制 | 提出参数本身不保证更新。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-193"></a>

### LEARN-193 · 严格运行投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection to the original run |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 给定严格有限运行。 |
| 数学结论 | 相同预算、起点和结果满足原运行关系。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.StrictRun.toRun`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L148) |
| 适用限制 | 反向蕴含被反例 107 排除。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-194"></a>

### LEARN-194 · 零估计优先停止

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Priority of measured zero |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 预算为正，严格运行本轮有零估计。 |
| 数学结论 | 返回原参数与原评分，即使存在改进方向。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.StrictRun.zero_result`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L161) |
| 适用限制 | 仅在此分支确定结果。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-195"></a>

### LEARN-195 · 全缺轮消耗一步

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One round for absent measurements |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 本轮满足割线契约且估计缺失。 |
| 数学结论 | 正预算严格运行等价于同一对端点下少一轮的严格运行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.missing_iff`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L169) |
| 适用限制 | 后续轮的扰动与估计可变化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-196"></a>

### LEARN-196 · 严格运行的复验与评分界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Verified return of a strict search |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 严格运行从已验参数评分对开始。 |
| 数学结论 | 结果通过复验且评分不增。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.StrictRun.verified`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L178) |
| 适用限制 | 不能推出全部中间候选都通过。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-197"></a>

### LEARN-197 · 严格运行保持最优值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of an attained minimum |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 起点是已验集合上的全局最优点。 |
| 数学结论 | 终点仍全局最优且分数相同。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.StrictRun.preserve_best`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L183) |
| 适用限制 | 同分时参数可变化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-198"></a>

### LEARN-198 · 有限严格运行存在

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a finite strict run |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 所有正预算和已验点的估计满足记录契约，起点已验。 |
| 数学结论 | 每个有限预算均存在严格运行结果。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.exists_strictRun`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L189) |
| 适用限制 | 允许多重最优方向，不主张结果唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-199"></a>

### LEARN-199 · 带样本记录的算法返回值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Return with labelled samples and a verified seed |
| 来源 | [第 5 章 P2-02](Chapter5Coverage.md#search-priority) · 算法 1 的项目补充 |
| 数学假设 | 训练与测试正负样本各自平衡，起点已验，并给出严格运行。 |
| 数学结论 | 结果通过原离线复验且评分不增。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Search.AlgorithmOne.verified`](../ILeanSafeAutonomyCBF/Learning/SearchPriority.lean#L226) |
| 适用限制 | 不保证学习器拟合、独立抽样或泛化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-200"></a>

### LEARN-200 · 带符号幂在非零点的光滑性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Signed powers away from zero |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 幂函数的自变量非零，尺度和指数任意。 |
| 数学结论 | 在该点满足指定阶的 ContDiffAt。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.contDiffAt_powerGain_of_ne`](../ILeanSafeAutonomyCBF/Learning/PowerSmooth.lean#L24) |
| 适用限制 | 对趋近零点的区域不提供统一导数界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-201"></a>

### LEARN-201 · 奇整数增益的全局光滑性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Odd polynomial powers |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 指数为奇自然数，采用带符号延拓。 |
| 数学结论 | 增益等于多项式并满足指定阶的全局光滑性。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.contDiff_powerGain_of_odd`](../ILeanSafeAutonomyCBF/Learning/PowerSmooth.lean#L38) |
| 适用限制 | 偶数次幂的带符号延拓一般不同于普通多项式。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-202"></a>

### LEARN-202 · 高于所需阶数的实幂

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Smoothness below the real exponent |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 自然数 k 严格小于实指数 q。 |
| 数学结论 | 带符号幂增益在整个实轴上属于 Cᵏ。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.contDiff_powerGain_of_lt`](../ILeanSafeAutonomyCBF/Learning/PowerSmooth.lean#L90) |
| 适用限制 | 等号情形需另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-203"></a>

### LEARN-203 · 带符号幂的局部充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local smoothness alternatives for signed powers |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 自变量非零、指数大于 k 或指数是奇自然数，三者至少一项成立。 |
| 数学结论 | 在当前自变量处满足 k 阶光滑性。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.contDiffAt_powerGain`](../ILeanSafeAutonomyCBF/Learning/PowerSmooth.lean#L104) |
| 适用限制 | 未断言这是一般复合函数可微的必要条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-204"></a>

### LEARN-204 · 合法指数保证一阶光滑

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One continuous derivative for admissible exponents |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 指数 q ≥ 1。 |
| 数学结论 | 带符号幂增益全局 C¹。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.contDiff_one_powerGain`](../ILeanSafeAutonomyCBF/Learning/PowerSmooth.lean#L112) |
| 适用限制 | 单独使用不能得到二阶光滑。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-205"></a>

### LEARN-205 · 零点可微的精确指数条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact differentiability threshold at zero |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 尺度非零，指数严格为正。 |
| 数学结论 | 带符号幂在零点可微当且仅当指数至少为 1。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.differentiableAt_powerGain_zero_iff`](../ILeanSafeAutonomyCBF/Learning/PowerSmooth.lean#L119) |
| 适用限制 | 仅指增益函数自身，复合后可能发生抵消。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-206"></a>

### LEARN-206 · 高阶递推的逐层光滑性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local smoothness of recursive HOCBF levels |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 输出在给定时空点为 Cᵐ，漂移为 Cᵐ⁻¹，各待求导增益在实际层值处满足剩余阶数要求。 |
| 数学结论 | 对 i＜m，第 i 层在该点有 m−i 阶连续导数。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfPsi_contDiffAt`](../ILeanSafeAutonomyCBF/Learning/PowerChain.lean#L32) |
| 适用限制 | 未推出相对阶或低阶输入项消失。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-207"></a>

### LEARN-207 · 逐层幂次条件推出可微

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Differentiability from local power conditions |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 实际点满足 PowerCondition，输出和漂移具备规定光滑性。 |
| 数学结论 | 所有低于末行的层在该点可微。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.PowerCondition.differentiableAt`](../ILeanSafeAutonomyCBF/Learning/PowerChain.lean#L67) |
| 适用限制 | 可逐点使用，不自动覆盖整条解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-208"></a>

### LEARN-208 · 一二阶问题的幂次条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Power condition up to order two |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | Valid 成立，指定阶数至多为二。 |
| 数学结论 | 在任意时空点满足逐层幂次条件。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Valid.powerCondition_of_le_two`](../ILeanSafeAutonomyCBF/Learning/PowerChain.lean#L78) |
| 适用限制 | 阶数为零时条件空真，仍需另查正阶。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-209"></a>

### LEARN-209 · 实际回放上的幂次证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Regularity from powers along a replay |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 尺度非负，沿闭时域核验输出、漂移、增益和低阶输入项。 |
| 数学结论 | 得到原 Online.Regular 证书。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.regular_of_power`](../ILeanSafeAutonomyCBF/Learning/PowerChain.lean#L88) |
| 适用限制 | 独立于求解存在性和安全余量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-210"></a>

### LEARN-210 · 二阶以内从合法参数构造正则证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Regularity up to order two |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | Valid 成立，各阶数至多为二，实际轨迹上输出、漂移光滑且低阶输入项消失。 |
| 数学结论 | 不再另查各层幂次即可得到 Online.Regular。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Valid.regular_of_le_two`](../ILeanSafeAutonomyCBF/Learning/PowerChain.lean#L102) |
| 适用限制 | 不省略初值和实际保持段的行约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-211"></a>

### LEARN-211 · 递推末行给出真实轨迹导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Last recursive row along a solution |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 正阶，给定时间集上的真实解，末次被求导层在指定时空点可微。 |
| 数学结论 | 沿解的集内导数为末行数值减最后增益。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hasDerivWithinAt_hocbfValue`](../ILeanSafeAutonomyCBF/Learning/RowDerivative.lean#L28) |
| 适用限制 | 只解释最后一次求导，不替代所有层的安全证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-212"></a>

### LEARN-212 · 末行与集内导数的等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Residual as a within derivative plus gain |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 前述求导条件及时间集在该点的导数唯一性。 |
| 数学结论 | 末行等于 derivWithin 加上最后增益。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbfValue_eq_derivWithin`](../ILeanSafeAutonomyCBF/Learning/RowDerivative.lean#L44) |
| 适用限制 | 不能在单点时间集无条件识别导数值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-213"></a>

### LEARN-213 · 最优保持段上的真实导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative along an optimal hold |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 实际求解与 Regular 成立，指定必要保持段及其闭区间内时刻。 |
| 数学结论 | 沿该段最后被求导层的导数等于 value 减增益。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Solves.hasDerivWithinAt_value`](../ILeanSafeAutonomyCBF/Learning/RowDerivative.lean#L64) |
| 适用限制 | 切换处沿各自保持段取导数，不要求两侧相等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-214"></a>

### LEARN-214 · 分类器正则性要求正阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive orders of regular classifiers |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 给定分类器满足 Regular。 |
| 数学结论 | 每一项的阶数均严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.order_pos`](../ILeanSafeAutonomyCBF/Learning/RowDerivative.lean#L78) |
| 适用限制 | 单独计算 inputs 不包含此项检查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-215"></a>

### LEARN-215 · 零阶排除初始核心

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero order excludes core membership |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 至少一条分类器约束的阶数为零。 |
| 数学结论 | 任何状态都不属于对应 core。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.not_mem_core_of_zero`](../ILeanSafeAutonomyCBF/Learning/RowDerivative.lean#L83) |
| 适用限制 | 不排除代数输入集合非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-216"></a>

### LEARN-216 · 式 (5.21) 的真实变化率判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Classifier inputs via the actual time derivative |
| 来源 | [第 5 章 P2-03](Chapter5Coverage.md#power-regularity) · 式 (5.4)、(5.21) 的项目补充 |
| 数学假设 | 分类器满足 Regular，给定真实解和非负时刻，时间集在该点导数唯一。 |
| 数学结论 | 控制属于 inputs 当且仅当输入可用且实际末层变化率加增益非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.mem_inputs_iff_rate`](../ILeanSafeAutonomyCBF/Learning/RowDerivative.lean#L89) |
| 适用限制 | 单点判据不推导整段安全或未来递归可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 5 章 P2-04 · 全局解存在性与二阶重启

<a id="dyn-025"></a>

### DYN-025 · 保留状态和逐时条件的统一步长拼接

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform continuation with state and time predicates |
| 来源 | [第 5 章 P2-04](Chapter5Coverage.md#global-restarts) · 定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 固定同一向量场。每个后续时刻、每个域内起点都有统一正时长的闭段解，整段留在域内且满足指定的逐时条件。 |
| 数学结论 | 从域内每个指定起点构造一条半轴解，同时保持域与逐时条件。 |
| Lean 声明 | [`SafeAutonomyCBF.exists_solutionFrom_of_uniform_step`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L99) |
| 适用限制 | 只构造一条解。未要求唯一性，也未断言每条解均满足这些条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-026"></a>

### DYN-026 · 从全空间前向完备限制到起点集合

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restrict forward completeness to a set of starts |
| 来源 | [第 5 章 P2-04](Chapter5Coverage.md#global-restarts) · 定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 闭环从每个状态在时间零都有全局解。 |
| 数学结论 | 对任意给定集合，均满足 IsForwardCompleteOn。 |
| Lean 声明 | [`SafeAutonomyCBF.IsForwardComplete.onSet`](../ILeanSafeAutonomyCBF/Dynamics/Continuation.lean#L182) |
| 适用限制 | 只限制起点，未要求轨迹始终留在集合内。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-120"></a>

### FEAS-120 · 可行域内实际运行的存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of feasible runs under invariance |
| 来源 | [第 5 章 P2-04](Chapter5Coverage.md#global-restarts) · 定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 同一闭环对指定可行域满足定义 5.2。 |
| 数学结论 | 从每个可行起点存在始终可行的全局解，当且仅当可行域内每个起点有全局解。 |
| Lean 声明 | [`SafeAutonomyCBF.IsFeasibilityForwardInvariant.exists_feasible_iff`](../ILeanSafeAutonomyCBF/Feasibility/Existence.lean#L25) |
| 适用限制 | 不要求域外完备。空域时两侧均为空真，具体调用还需给出一个可行起点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-121"></a>

### FEAS-121 · 全局闭环解与逐时新计划的存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global runs with feasible fixed-horizon restarts |
| 来源 | [第 5 章 P2-04](Chapter5Coverage.md#global-restarts) · 定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 固定经典 OCP、反馈和可行初态集，满足可行性前向不变。 |
| 数学结论 | 每个可行起点均有一条全局解，沿它每时刻都有同长可行计划，当且仅当该闭环在可行起点集上有解。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.exists_restarts_iff`](../ILeanSafeAutonomyCBF/Feasibility/Existence.lean#L40) |
| 适用限制 | 单个计划的输入可以随重启时刻变化，无最优性或无限时域计划要求。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-217"></a>

### LEARN-217 · 精确分类与高阶初值确定核心集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Identification of the high-order core |
| 来源 | [第 5 章 P2-04](Chapter5Coverage.md#global-restarts) · 定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 分类器正则、联合分类精确，且每个可行初态的所有正阶初值层均非负。 |
| 数学结论 | 高阶核心集等于目标可行域。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.core_eq_of_exact`](../ILeanSafeAutonomyCBF/Learning/CertifiedRegion.lean#L182) |
| 适用限制 | 集合等式本身不产生解，也不验证沿解共同输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-218"></a>

### LEARN-218 · 定理 5.1 的全局执行与重启见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global execution with exact classification |
| 来源 | [第 5 章 P2-04](Chapter5Coverage.md#global-restarts) · 定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 满足 LEARN-067 的假设，目标取物理 OCP 的可行初态集。另有域内各初态的全局解，以及一个指定可行起点。 |
| 数学结论 | 得到从该点出发的一条全局解，沿它同时保有高阶核心、共同学习输入及每时刻的新计划。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.exists_restarts_of_exact`](../ILeanSafeAutonomyCBF/Learning/GlobalRestarts.lean#L31) |
| 适用限制 | 仅对全局解作全称检验不能提供解存在性。无需在可行域外求解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-219"></a>

### LEARN-219 · 由局部学习行构造全局可重启轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global restarts from certified local segments |
| 来源 | [第 5 章 P2-04](Chapter5Coverage.md#global-restarts) · 定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 分类器正则且接受集包含于物理可行域。起点在核心内。从任一核心状态、任一非负时刻有统一正时长的闭环解段满足共同学习行。 |
| 数学结论 | 用区间保持得到末端核心，连续拼接出一条全局解，沿它保有各层、共同输入及逐时物理重启见证。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.exists_restarts_of_uniform_step`](../ILeanSafeAutonomyCBF/Learning/GlobalRestarts.lean#L51) |
| 适用限制 | 无须预设下一次可行或全空间完备。未推出非唯一闭环的所有解都保持可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 5 章 P2-05 · 连续精确分类的存在判据

<a id="learn-220"></a>

### LEARN-220 · 分数复合连续蕴含正类相对闭

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Relative closedness on the comparison domain |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 在比较域 Ω 上标签精确，分数与特征的复合在 Ω 上连续。 |
| 数学结论 | 正类在 Ω 的子空间拓扑中闭。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.FitsStates.isClosed_on`](../ILeanSafeAutonomyCBF/Learning/ContinuousLabels.lean#L30) |
| 适用限制 | 不要求特征或分数单独连续。Ω 外的标签不受限制。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-221"></a>

### LEARN-221 · 全域连续复合要求目标闭

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closedness forced by continuous composite scores |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 所有状态均参与比较，分数与特征的复合连续，判定精确。 |
| 数学结论 | 目标状态集是闭集。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.FitsStates.isClosed`](../ILeanSafeAutonomyCBF/Learning/ContinuousLabels.lean#L39) |
| 适用限制 | 只给出必要条件，不要求状态空间可度量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-222"></a>

### LEARN-222 · 正类特征的极限约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closure obstruction in feature space |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 特征分数连续且在 Ω 上精确，某个域内状态的特征落入正类特征的闭包。 |
| 数学结论 | 该状态必为正类。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.FitsStates.of_mem_featureClosure`](../ILeanSafeAutonomyCBF/Learning/ContinuousLabels.lean#L47) |
| 适用限制 | 只约束比较域内的状态。不要求特征映射连续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-223"></a>

### LEARN-223 · 负距离分数的 Lipschitz 界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lipschitz bound for the negative distance score |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 特征空间是伪度量空间，给定任意子集。 |
| 数学结论 | distanceScore 是常数不超过 1 的 Lipschitz 分数。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.lipschitz_distanceScore`](../ILeanSafeAutonomyCBF/Learning/ContinuousLabels.lean#L66) |
| 适用限制 | 空集分支恒为 −1。构造不提供可微性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-224"></a>

### LEARN-224 · 负距离分数精确接受闭包

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Acceptance of the closure by the distance score |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 特征空间是伪度量空间，接受规则为分数非负。 |
| 数学结论 | 分数非负当且仅当特征属于给定集合的闭包。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.distanceScore_nonneg_iff`](../ILeanSafeAutonomyCBF/Learning/ContinuousLabels.lean#L72) |
| 适用限制 | 非空类使用负距离，正类分数可以恰为零，不提供正间隔。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-225"></a>

### LEARN-225 · 特征分数可由单位 Lipschitz 函数实现的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Criterion for a one-Lipschitz feature score |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 特征空间是伪度量空间，比较域与标签固定。 |
| 数学结论 | 存在 Lipschitz 常数不超过 1 的精确分数，当且仅当域内没有负类特征落入正类特征闭包。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.exists_lipschitz_fitsStates_iff`](../ILeanSafeAutonomyCBF/Learning/ContinuousLabels.lean#L81) |
| 适用限制 | 只保证存在一个分数，不限制模型族，也不保证训练产生该分数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-226"></a>

### LEARN-226 · 任意特征下连续精确分类的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact continuous classification on feature space |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 特征空间是伪度量空间，精确性只在比较域上要求。 |
| 数学结论 | 存在定义在整个特征空间上的连续精确分数，当且仅当比较域内的负类特征与正类特征的闭包不相交。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.exists_continuous_fitsStates_iff`](../ILeanSafeAutonomyCBF/Learning/ContinuousLabels.lean#L95) |
| 适用限制 | 若特征映射不连续，分数函数连续也未必使状态上的复合连续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-227"></a>

### LEARN-227 · 恒等特征下连续精确分类与闭性等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuous full-state scores exactly characterize closed targets |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 状态空间是伪度量空间，比较全空间，特征取恒等映射。 |
| 数学结论 | 存在连续的精确非负判定分数，当且仅当目标集闭。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.exists_continuous_fitsStates_id_iff`](../ILeanSafeAutonomyCBF/Learning/ContinuousLabels.lean#L110) |
| 适用限制 | 包括空集与全集。不能直接推出式 (5.21) 所需的正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-228"></a>

### LEARN-228 · 受限比较域上连续精确分类与相对闭性等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuous full-state realization on a restricted domain |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 状态空间是伪度量空间，特征取恒等映射，比较域 Ω 任意。 |
| 数学结论 | 存在整个空间上的连续分数在 Ω 上精确分类，当且仅当目标集与 Ω 的交在 Ω 中相对闭。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.exists_continuous_fitsStates_id_on_iff`](../ILeanSafeAutonomyCBF/Learning/ContinuousLabels.lean#L123) |
| 适用限制 | Ω 无须闭。分数的域外判定可与目标不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-229"></a>

### LEARN-229 · 连续分数的联合接受集闭

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closedness of the joint acceptance set |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 每条状态分数在整个状态空间上连续。 |
| 数学结论 | 共同非负的接受集是闭集。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.isClosed_accepted`](../ILeanSafeAutonomyCBF/Learning/ClosedRegion.lean#L27) |
| 适用限制 | 指标族可以为空或无限。不涉及共同控制的存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-230"></a>

### LEARN-230 · 正则分类器的状态分数可微

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Differentiability of regular classifier scores |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | StateClassifier 满足既有 Regular 条件。 |
| 数学结论 | 用正相对阶的零阶 Lie 导数条件推出每个状态分数可微。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.differentiable_score`](../ILeanSafeAutonomyCBF/Learning/ClosedRegion.lean#L39) |
| 适用限制 | 可微性本身不能反推正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-231"></a>

### LEARN-231 · 定理 5.1 中正则且精确的分类器要求目标闭

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed targets required by exact regular classifiers |
| 来源 | [第 5 章 P2-05](Chapter5Coverage.md#continuous-labels) · 式 (5.20)–(5.21) 与定理 5.1 的项目补充 |
| 数学假设 | 给定系统的状态分类器满足 Regular 且其接受集精确等于目标集。 |
| 数学结论 | 目标集在整个状态空间中闭。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.Regular.isClosed_of_exact`](../ILeanSafeAutonomyCBF/Learning/ClosedRegion.lean#L46) |
| 适用限制 | 闭性不能替代分类器正则性、初值检查、逐时输入或解存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-035"></a>

### OCP-035 · 有限族物理约束的等价标量编码

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative encoding of a finite conjunction |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 约束族由有限类型索引，每行是实值函数。 |
| 数学结论 | 负的违反量平方和非负，当且仅当所有约束同时非负。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.conjunction_nonneg_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Conjunction.lean#L31) |
| 适用限制 | 允许空族。只比较同一状态上的取值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-036"></a>

### OCP-036 · 违反量平方和编码连续可微

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuous differentiability of the scalar encoding |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 有限族每个物理输出均为 C¹。 |
| 数学结论 | 截断后平方、求和再取负所得标量输出仍为 C¹。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.conjunction_contDiff`](../ILeanSafeAutonomyCBF/OptimalControl/Conjunction.lean#L72) |
| 适用限制 | 不保证二阶可微，也不自动满足相对阶条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ocp-037"></a>

### OCP-037 · 可行点处标量编码的导数为零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero derivative of the encoding on the physical region |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 每个物理输出均为 C¹，所有行在该点非负。 |
| 数学结论 | 该点处标量编码的 Fréchet 导数为零，包括约束取等号的边界。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.fderiv_conjunction_eq_zero`](../ILeanSafeAutonomyCBF/OptimalControl/Conjunction.lean#L79) |
| 适用限制 | 原各行控制系数可能非零，不能以编码导数替换原约束导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-122"></a>

### FEAS-122 · 共同计划按指标重排后仍有效

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reindexing a shared physical plan |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 给定满足所有物理行的经典计划，以及新指标到原指标的映射。 |
| 数学结论 | 相同起点、时域、轨迹和输入满足重排后的所有行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RowsPlan.reindex`](../ILeanSafeAutonomyCBF/Feasibility/Family.lean#L39) |
| 适用限制 | 删去某些行后，反向推断需要另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-123"></a>

### FEAS-123 · 联合物理可行蕴含每行可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Each physical row inherits a common plan |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 存在一条共同轨迹与一个共同输入满足全部物理行。 |
| 数学结论 | 给定任意一行，单独检查该行的物理问题可行。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RowsFeasible.single`](../ILeanSafeAutonomyCBF/Feasibility/Family.lean#L44) |
| 适用限制 | 各行分别可行时，控制见证可能互不相容。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-124"></a>

### FEAS-124 · 共同计划平移后保留剩余时长

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Remaining horizon of a translated common plan |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 给定闭段 [0,T] 上的共同计划及段内时刻 a。 |
| 数学结论 | 平移轨迹及其时变输入，在真实状态 x(a) 取得时长 T−a 的计划。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.RowsPlan.suffix`](../ILeanSafeAutonomyCBF/Feasibility/Family.lean#L50) |
| 适用限制 | a=T 时只剩单点。完整 T 重启需另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-125"></a>

### FEAS-125 · 多行物理可行域的逐时重启等价式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Fixed-horizon restarts of a common physical plan |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 给定系统、行族、固定时长与闭环控制器。 |
| 数学结论 | 可行域前向不变等价于每条可行起点的全局解在每一时刻都有完整时长的新共同计划。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.rows_invariant_iff`](../ILeanSafeAutonomyCBF/Feasibility/Family.lean#L62) |
| 适用限制 | 每次可另选一对轨迹和输入。全称量词不保证有全局解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-126"></a>

### FEAS-126 · 多行可行域内实际运行的存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Actual executions with shared restarts |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 多行可行起点集在指定闭环下前向不变。 |
| 数学结论 | 每个可行起点都有全局解且该解可逐时共同重启，当且仅当闭环在可行域内有全局解。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.exists_rows_restarts_iff`](../ILeanSafeAutonomyCBF/Feasibility/Family.lean#L70) |
| 适用限制 | 只要求域内有解。每个时刻都要共用一个计划满足全部行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-127"></a>

### FEAS-127 · 同一轨迹和输入下经典约束与多行计划等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Witness-preserving equivalence of physical constraints |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 原输出非负与全体物理行非负在每个状态上等价。 |
| 数学结论 | 给定同一轨迹、输入，经典可行性与多行共同计划等价。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.feasible_iff_rowsPlan`](../ILeanSafeAutonomyCBF/Feasibility/RowBridge.lean#L28) |
| 适用限制 | 不要求行数有限。没有比较 CBF 导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-128"></a>

### FEAS-128 · 分段计划转为多行经典计划的速度匹配判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Velocity matching for a stitched physical plan |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 分段执行合格且拼接状态逐时满足所有物理行。 |
| 数学结论 | 拼接轨迹及输入构成经典共同计划，当且仅当内部切换点的左右状态速度匹配。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.PiecewiseAdmissible.rowsPlan_iff`](../ILeanSafeAutonomyCBF/Feasibility/RowBridge.lean#L39) |
| 适用限制 | 针对指定的拼接对，不排除其他计划。允许输入跳变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-129"></a>

### FEAS-129 · 替换物理约束后从指定初态双向转换计划

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Classical and shared plans from a specified state |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 有限族每行 C¹，给定重启状态及一对轨迹和输入。 |
| 数学结论 | 以该状态更新编码后的 OCP，经典可行当且仅当同一对见证是所有物理行的共同计划。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.withRows_feasible_iff`](../ILeanSafeAutonomyCBF/Feasibility/RowBridge.lean#L59) |
| 适用限制 | 替换原输出。需保留的旧约束也应包含在行族中。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-130"></a>

### FEAS-130 · 标量编码保持多行物理可行起点集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasible starts of the scalar encoding |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 有限族每行 C¹，保留原系统、输入盒和规划时长。 |
| 数学结论 | 属于替换后 OCP 的可行起点集，等价于存在满足所有行的一对共同轨迹和输入。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.mem_withRows_iff`](../ILeanSafeAutonomyCBF/Feasibility/RowBridge.lean#L65) |
| 适用限制 | 只比较可行性，不要求存在最优解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="feas-131"></a>

### FEAS-131 · 标量编码的前向不变性与多行重启等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance and shared restarts after encoding |
| 来源 | [第 5 章 P2-06](Chapter5Coverage.md#joint-restarts) · 式 (5.1)、定义 5.2 与定理 5.1 的项目补充 |
| 数学假设 | 有限族每行 C¹，给定经典 OCP 和固定反馈。 |
| 数学结论 | 编码域前向不变当且仅当在每条合格全局解的每一时刻，都能从当前状态重新规划原时长的共同计划。 |
| Lean 声明 | [`SafeAutonomyCBF.OCP.withRows_invariant_iff`](../ILeanSafeAutonomyCBF/Feasibility/RowBridge.lean#L70) |
| 适用限制 | 新计划可另选输入。实际全局解存在性另查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-232"></a>

### LEARN-232 · 两轮首次停止的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Two-round first stopping criterion |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 给定同一协议、模型序列与批次序列，从零编号。 |
| 数学结论 | 在下标 1 首停等价于从空模型开始、两轮合法、首轮未停且次轮停止。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.run_one_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackGuarantee.lean#L24) |
| 适用限制 | 只要求首轮拟合替换，停止后不要求继续训练。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-233"></a>

### LEARN-233 · 同一运行的首次停止下标唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of the first stopping index |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 同一模型和数据序列在两个下标满足 Run。 |
| 数学结论 | 两个下标相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.Run.unique_index`](../ILeanSafeAutonomyCBF/Learning/FeedbackGuarantee.lean#L42) |
| 适用限制 | 不保证运行必停或不同随机抽样有相同下标。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-234"></a>

### LEARN-234 · 提取停止前的实际训练与替换

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Extracting the fitted replacement before stopping |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 已取得 Run，所选下标严格早于首次停止。 |
| 数学结论 | 存在两组非空、互斥的训练和测试编号，均来自保留集且满足协议的 unbiased 条件，下一模型由其中的训练观测拟合得到。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Feedback.Protocol.Run.fit_at`](../ILeanSafeAutonomyCBF/Learning/FeedbackGuarantee.lean#L50) |
| 适用限制 | Split 不要求两组并集覆盖保留集。完整覆盖和统计独立需另证，拟合见证也不保证训练记录唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-235"></a>

### LEARN-235 · 单步反馈调用数等于保留数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One query per retained draw |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 批次满足 Recorded，标签等于同一在线问题的深度一反馈判据。 |
| 数学结论 | 调用总数等于保留编号数。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.recorded_one_calls`](../ILeanSafeAutonomyCBF/Learning/FeedbackGuarantee.lean#L70) |
| 适用限制 | 不将被筛掉的抽样计入分母。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-236"></a>

### LEARN-236 · 单步反馈失败编号的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact failure criterion for a retained draw |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 真实深度一标签，按当前模型完整记录。 |
| 数学结论 | 失败当且仅当编号来自本池、状态获准且当前模型对应的点问题不可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.recorded_one_failure_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackGuarantee.lean#L78) |
| 适用限制 | 空模型使用原 QP，已有模型使用增广 QP。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-237"></a>

### LEARN-237 · 小阈值下停止等价于保留点全部可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict stop versus feasibility of admitted draws |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 真实单步记录，保留数 N 为正，协议正阈值满足 εN ≤ 1。 |
| 数学结论 | 严格停止当且仅当每个被接纳的抽样点都能通过当轮 QP。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.stops_one_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackGuarantee.lean#L93) |
| 适用限制 | 未覆盖状态不在量词内。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-238"></a>

### LEARN-238 · 穷尽抽样下的停止保证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility on an exhaustively sampled target |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 满足单步小阈值条件且已停，目标中每一点均由获准抽样命中。 |
| 数学结论 | 目标上当轮问题处处可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.feasible_of_stopped_pool`](../ILeanSafeAutonomyCBF/Learning/FeedbackGuarantee.lean#L111) |
| 适用限制 | 目标覆盖必须另证，有限样本通常无法穷尽连续域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-239"></a>

### LEARN-239 · 共同输入余量保证闭球内增广可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A common control margin on a closed ball |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 同一合法输入在球心满足每条硬行的余量下界，各行在闭球上有对应 Lipschitz 界。 |
| 数学结论 | 闭球内每点的增广 QP 可行，可逐点重选 CLF 松弛。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.AugmentedMargin.feasible`](../ILeanSafeAutonomyCBF/Learning/AugmentedMargin.lean#L51) |
| 适用限制 | 不要求该输入最优，不涵盖有上界的松弛。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-240"></a>

### LEARN-240 · 有限覆盖下的增广可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Augmented feasibility by a finite cover |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 目标域被有限个闭球覆盖，各中心均有共同输入余量证书。 |
| 数学结论 | 固定模型和时刻的增广 QP 在目标上处处可行。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_of_cover`](../ILeanSafeAutonomyCBF/Learning/AugmentedMargin.lean#L60) |
| 适用限制 | 各球可用不同输入，不保证反馈连续或后继可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-241"></a>

### LEARN-241 · 增广可行域的闭性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closedness of the augmented feasible set |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 输入集紧，固定模型和时刻下每条物理与学习硬行关于状态、输入联合连续。 |
| 数学结论 | 消去自由松弛后投影，增广可行状态集闭。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.isClosed_augmented_feasible`](../ILeanSafeAutonomyCBF/Learning/AugmentedMargin.lean#L71) |
| 适用限制 | 单凭分类得分连续不能推出硬行联合连续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-242"></a>

### LEARN-242 · 从稠密成功集推广增广可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Extending augmented feasibility to limits |
| 来源 | [第 5 章 P2-07](Chapter5Coverage.md#feedback-rounds) · 图 5.5 与式 (5.22) 的项目补充 |
| 数学假设 | 紧输入及硬行联合连续，同一模型和时刻的成功集闭包包含目标。 |
| 数学结论 | 目标上处处存在满足全部增广约束的输入和松弛。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.augmented_of_dense`](../ILeanSafeAutonomyCBF/Learning/AugmentedMargin.lean#L100) |
| 适用限制 | 不能直接合并来自不同模型的成功记录。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-243"></a>

### LEARN-243 · 逐行符号与平移筛选

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint acceptance from translated sign tests |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 对每个状态 x 和指标 j，分类分数满足 H′ⱼ(x+d) ≥ 0 ↔ Hⱼ(x) ≥ 0。 |
| 数学结论 | 两侧接受域在平移下逐点对应，均接纳零分。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.sameAcceptance_of_sign`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L31) |
| 适用限制 | 不保证导数、输入约束或高阶初值等价。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-244"></a>

### LEARN-244 · 一阶学习初始层的平移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Translation of first-order initial layers |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 平移接受域对应，两模型的每条学习行均为一阶。 |
| 数学结论 | 两系统的学习核心初值条件等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.StateClassifier.SameAcceptance.core_one_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L37) |
| 适用限制 | 高阶还需比较后续初始层。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-245"></a>

### LEARN-245 · 全部增广决策平移的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact row criterion for decision transfer |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 原问题满足物理平移条件。固定时刻、状态与两侧模型。 |
| 数学结论 | 全部输入和松弛对可行性等价，当且仅当每个原可行决策的输入满足两侧学习行合取的条件等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Translation.augmented_feasible_iff_rows`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L56) |
| 适用限制 | 无需比较已被原问题排除的决策，单独的非空性等价更弱。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-246"></a>

### LEARN-246 · 增广非空性的共同原域判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonemptiness tests on a common baseline domain |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 物理平移成立，给定对应状态和时刻。 |
| 数学结论 | 增广可行性等价，当且仅当在同一原可行域中分别满足两组学习行的存在命题等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Translation.augmented_nonempty_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L69) |
| 适用限制 | 见证可不同，无法据此迁移指定的最优解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-247"></a>

### LEARN-247 · 空模型下的反馈平移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Translation without a previous model |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 原始点问题、时钟和动力学按平移对应。 |
| 数学结论 | 两个空模型满足反馈平移条件。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Translation.feedback_none`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L84) |
| 适用限制 | 尚未检查初筛或训练。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-248"></a>

### LEARN-248 · 已有模型下的反馈平移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Translation with fitted models |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 原系统平移，且所有时刻和状态在原可行域上满足学习输入等价。 |
| 数学结论 | 两侧使用指定模型时得到反馈平移证书。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Translation.feedback_some`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L91) |
| 适用限制 | 无需模型参数相同。新一轮替换后还需核查新模型。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-249"></a>

### LEARN-249 · 反馈点问题的双向可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Two-way feasibility of a feedback QP |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 给定反馈平移证书。 |
| 数学结论 | 对应点可行性等价，不可行性也随之保留。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.isFeasible_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L102) |
| 适用限制 | 逐点结论，单独使用不推出后继状态可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-250"></a>

### LEARN-250 · 固定决策的反馈目标保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Cost of a fixed feedback decision |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 反馈平移沿用原点问题及其目标。 |
| 数学结论 | 相同输入和松弛在对应状态处代价相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.cost_eq`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L108) |
| 适用限制 | 代价相等单独不保证该决策可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-251"></a>

### LEARN-251 · 全部反馈最优决策的双向迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of every feedback minimizer |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 反馈平移证书同时给出逐决策可行性及原目标对应。 |
| 数学结论 | 任意指定决策在两边的最优性等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.isOptimal_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L115) |
| 适用限制 | 不要求唯一，但未保证两侧选择同一个并列最优解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-252"></a>

### LEARN-252 · 反馈最小值取到性的双向迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment under feedback translation |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 给定反馈平移证书。 |
| 数学结论 | 一侧存在最优决策当且仅当另一侧存在。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.hasOptimum_iff`](../ILeanSafeAutonomyCBF/Learning/FeedbackTranslation.lean#L121) |
| 适用限制 | 不以非空代替最小值取到。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-253"></a>

### LEARN-253 · 完整最优保持窗口的平移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Translation of a full optimal window |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 反馈平移，初态与整条试验平移同一向量，控制和松弛不变。 |
| 数学结论 | 相同长度的完整最优窗口双向对应，含每段闭区间解。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.window_iff`](../ILeanSafeAutonomyCBF/Learning/TranslatedReplay.lean#L39) |
| 适用限制 | 不额外保证保持段上的状态安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-254"></a>

### LEARN-254 · 相容选解规则下的回放迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of rule-constrained replays |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 反馈平移，两侧规则在对应下标、状态与输入上等价。 |
| 数学结论 | 同一平移试验遵守选解规则的最优前缀双向对应。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.follows_iff`](../ILeanSafeAutonomyCBF/Learning/TranslatedReplay.lean#L61) |
| 适用限制 | 规则筛选最优输入，不能把不可执行选择记为不可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-255"></a>

### LEARN-255 · 沿已执行前缀的选解相容充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact selector agreement on an executed prefix |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 源试验按给定确定性规则执行完整前缀，问题满足反馈平移。 |
| 数学结论 | 平移前缀遵守目标规则当且仅当每个已访问采样点选择同一输入。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.follows_useInput_iff`](../ILeanSafeAutonomyCBF/Learning/TranslatedReplay.lean#L74) |
| 适用限制 | 只约束该前缀，不要求未到达状态的选解一致。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-256"></a>

### LEARN-256 · 带选解规则的真实标签与调用数迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Rule-aware transfer of labels and call counts |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 反馈平移、选解规则相容、两侧使用相同深度。 |
| 数学结论 | 对每个符号及实际调用数，存在对应回放的命题双向等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.replayLabel_iff`](../ILeanSafeAutonomyCBF/Learning/TranslatedReplay.lean#L90) |
| 适用限制 | 终端调用只检验可行性，失败前的每个保持段都需要实际最优解和轨迹。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-257"></a>

### LEARN-257 · 反馈标签与首次失败位置的双向迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | All feedback verdicts under translation |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 反馈平移，相同回放深度，不固定选解规则。 |
| 数学结论 | 所有可能的标签和调用数成对保留，负标签的首次失败下标也保留。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.feedbackLabel_iff`](../ILeanSafeAutonomyCBF/Learning/TranslatedReplay.lean#L111) |
| 适用限制 | 可能有多个不同的回放结果。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-258"></a>

### LEARN-258 · 确定性选择下的反馈标签迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Verdict transfer with deterministic selectors |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 反馈平移且确定性选择函数在对应状态逐时相等。 |
| 数学结论 | 同一深度下的选定回放标签及调用数双向对应。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.useInput_iff`](../ILeanSafeAutonomyCBF/Learning/TranslatedReplay.lean#L117) |
| 适用限制 | 不自动提供选中输入的最优性或轨迹存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-259"></a>

### LEARN-259 · 通过初筛的反馈样本迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transport of checked feedback observations |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 反馈平移，初筛接纳条件在对应状态等价。 |
| 数学结论 | 给定状态、标签和实际调用数的合法样本证据双向对应。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.checked_iff`](../ILeanSafeAutonomyCBF/Learning/TranslatedReplay.lean#L127) |
| 适用限制 | 若初筛包含高阶初值，需另证这些条件也相容。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-260"></a>

### LEARN-260 · 含退样的反馈批次双向迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Translation of a recorded feedback batch |
| 来源 | [第 5 章 P2-08](Chapter5Coverage.md#translated-replay) · 第 5.2.5 节与式 (5.22) 的项目补充 |
| 数学假设 | 协议使用同深度的实际反馈标签，反馈平移及接纳条件等价。 |
| 数学结论 | 对固定批次平移所有状态，保留编号、退样及标签调用信息，记录合法性等价。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.FeedbackTranslation.recorded_iff`](../ILeanSafeAutonomyCBF/Learning/TranslatedReplay.lean#L136) |
| 适用限制 | 重新拟合的协变性和随机抽样机制需独立证明。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-261"></a>

### LEARN-261 · 给定分数与首次取等下标的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Specified score at the first tight grid index |
| 来源 | [第 5 章 P3-02](Chapter5Coverage.md#score-evidence) · 式 (5.3)、(5.5) |
| 数学假设 | 给定试验、障碍、有限长度 n 及分数 d。 |
| 数学结论 | 评分为 d 当且仅当存在 k < n，该行在 k 取等、所有更早下标的行值非零，且该时刻障碍函数值为 d。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.sampled_score_iff_first_index`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L44) |
| 适用限制 | 更早行值可负。给定记录本身不能证明可行性或执行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-262"></a>

### LEARN-262 · 逐点最优记录的评分存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a sampled score under pointwise optimality |
| 来源 | [第 5 章 P3-02](Chapter5Coverage.md#score-evidence) · 式 (5.3)、(5.5) |
| 数学假设 | 对每个 k < n，记录中的控制与松弛是该网格状态下的全局最优决策。 |
| 数学结论 | 存在采样评分当且仅当记录中有一步的最优决策使指定行取等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.sampled_score_iff_optimal`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L64) |
| 适用限制 | 量化同一记录的决策。初态、动力学和实际保持尚需单独核验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-263"></a>

### LEARN-263 · 合法前缀中评分与首次取等的最优保持段的对应

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Scored optimal hold on a legal prefix |
| 来源 | [第 5 章 P3-02](Chapter5Coverage.md#score-evidence) · 式 (5.3)、(5.5) |
| 数学假设 | 给定同一试验的合法前缀，含长度界、初筛、初态一致、逐点最优及逐段动力学。 |
| 数学结论 | 分数为 d 当且仅当存在 k < n 的 ScoredHold 见证，含指定行在第 k 拍取等、该行在每个更早采样点严格为正，以及该拍的障碍值、最优性、保持输入及该段解。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.LegalPrefix.sampled_score_iff`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L75) |
| 适用限制 | 前缀可以很短。结论不保证采样间安全或余下步骤成功。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-264"></a>

### LEARN-264 · 完整最优回放中有界前缀的评分判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sampled score on a bounded prefix of a full replay |
| 来源 | [第 5 章 P3-02](Chapter5Coverage.md#score-evidence) · 式 (5.3)、(5.5) |
| 数学假设 | 该试验满足 Solves，且 n 不超过计划步数。 |
| 数学结论 | 前 n 个决策的采样分数为 d 当且仅当其中存在对应的首次取等的最优保持段见证。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.Solves.sampled_score_iff`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L90) |
| 适用限制 | 长度为零时两侧均假。不得从终点或域外指令取分。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-265"></a>

### LEARN-265 · 离线采样评分通过验证的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Verified sampled score from the accepted trial |
| 来源 | [第 5 章 P3-02](Chapter5Coverage.md#score-evidence) · 式 (5.3)、(5.5) |
| 数学假设 | 固定参数到试验、记录长度、目标集和障碍的映射，采用采样模式。 |
| 数学结论 | 验证通过等价于参数有效、记录等长、同一试验完整最优回放、达到目标且存在相应首次取等的最优保持段见证。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.sampled_verified_iff`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L98) |
| 适用限制 | 单独的评分或其他试验的最优解均不能替代这些条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-266"></a>

### LEARN-266 · 更换固定罚权保持点问题可行集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Fixed penalty replacement preserves the pointwise feasible set |
| 来源 | [第 5 章 P3-02](Chapter5Coverage.md#score-evidence) · 式 (5.3) 的固定罚权 |
| 数学假设 | 保持参数、时刻、状态及其他问题数据不变，新旧罚权非负。 |
| 数学结论 | 全部可行控制与松弛对组成的集合相等。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.reweight_feasibleSet`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L121) |
| 适用限制 | 不能据此转移最优性或后继状态。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-267"></a>

### LEARN-267 · 更换固定罚权保持给定记录的采样观测

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sampled observation of a fixed record under reweighting |
| 来源 | [第 5 章 P3-02](Chapter5Coverage.md#score-evidence) · 式 (5.3) 的固定罚权 |
| 数学假设 | 改变非负罚权，保持同一试验、参数、障碍及网格长度。 |
| 数学结论 | 观测窗口、残差及障碍值组成的采样观测相同。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.reweight_sampled`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L125) |
| 适用限制 | 重新求解后选择的记录可能改变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-268"></a>

### LEARN-268 · 同一决策的罚权代价差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Cost difference at a fixed decision |
| 来源 | [第 5 章 P3-02](Chapter5Coverage.md#score-evidence) · 式 (5.3) 的固定罚权 |
| 数学假设 | 同一点问题仅将非负罚权从 w 改为 w′，决策的松弛为 δ。 |
| 数学结论 | 新代价减旧代价等于 (w′ − w)δ²。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.reweight_cost_sub`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L129) |
| 适用限制 | 固定决策的等式，并非两个最优值的差。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="learn-269"></a>

### LEARN-269 · 增大罚权不增加最优松弛平方

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Monotonicity of optimal squared slack under a larger penalty |
| 来源 | [第 5 章 P3-02](Chapter5Coverage.md#score-evidence) · 式 (5.3) 的固定罚权 |
| 数学假设 | 在相同时刻和状态严格增大非负罚权，两边各给出一个全局最优决策。 |
| 数学结论 | 新最优决策的松弛平方不超过旧值，允许多解。 |
| Lean 声明 | [`SafeAutonomyCBF.Learning.Online.reweight_optimal_slack_sq_le`](../ILeanSafeAutonomyCBF/Learning/ScoreEvidence.lean#L137) |
| 适用限制 | 不保证控制相同、严格下降或沿不同状态轨迹逐时单调。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-034"></a>

### CON-034 · 相反转向系数下的较小残差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Minimum of two opposed residuals |
| 来源 | [第 5 章 P2-09](Chapter5Coverage.md#opposed-rows) · 第 5.2.6 节双圆盘约束的项目补充 |
| 数学假设 | 两行共享基准项和加速度项，转向系数相反。 |
| 数学结论 | 给定指令下，较小残差等于公共项减去转向项的绝对值。 |
| Lean 声明 | [`SafeAutonomyCBF.OpposedRows.min_eq`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean#L40) |
| 适用限制 | 逐点恒等式，无需假定指令在输入盒内。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-035"></a>

### CON-035 · 给定转向与加速度的共同输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact test for a common command |
| 来源 | [第 5 章 P2-09](Chapter5Coverage.md#opposed-rows) · 第 5.2.6 节双圆盘约束的项目补充 |
| 数学假设 | 两条对称转向行和指定的输入盒。 |
| 数学结论 | 共同输入当且仅当指令在盒内，且公共项不小于转向项绝对值。 |
| Lean 声明 | [`SafeAutonomyCBF.OpposedRows.mem_joint_iff`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean#L51) |
| 适用限制 | 输入顺序为转向、加速度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-036"></a>

### CON-036 · 单条约束的精确最大余量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attained maximum for each separate row |
| 来源 | [第 5 章 P2-09](Chapter5Coverage.md#opposed-rows) · 第 5.2.6 节双圆盘约束的项目补充 |
| 数学假设 | 转向、加速度半宽非负，公共加速度系数非正，转向幅值系数非负。 |
| 数学结论 | 每条残差的最大值为 M + kW，最低加速度与该行有利的转向端点达到最大值。 |
| Lean 声明 | [`SafeAutonomyCBF.OpposedRows.single_max`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean#L62) |
| 适用限制 | 两个最大值可能需要不同输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-037"></a>

### CON-037 · 两条约束的精确最大最小余量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attained maximum of the smaller residual |
| 来源 | [第 5 章 P2-09](Chapter5Coverage.md#opposed-rows) · 第 5.2.6 节双圆盘约束的项目补充 |
| 数学假设 | 两个输入半宽非负，公共加速度系数非正。 |
| 数学结论 | 较小残差在输入盒上的最大值为 M，由零转向和最低加速度取到。 |
| Lean 声明 | [`SafeAutonomyCBF.OpposedRows.joint_max`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean#L81) |
| 适用限制 | 不要求转向系数非零或严格有利的制动方向。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-038"></a>

### CON-038 · 最大最小余量的唯一取到点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique maximizer for the common margin |
| 来源 | [第 5 章 P2-09](Chapter5Coverage.md#opposed-rows) · 第 5.2.6 节双圆盘约束的项目补充 |
| 数学假设 | 加速度系数严格为负，转向系数非零，给定指令属于输入盒。 |
| 数学结论 | 较小残差等于 M 当且仅当零转向且加速度达到下界。 |
| Lean 声明 | [`SafeAutonomyCBF.OpposedRows.joint_attains_iff`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean#L93) |
| 适用限制 | 最优共同余量可能为负，不能据此宣称 QP 可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-039"></a>

### CON-039 · 两条相反转向约束分别可行的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Separate feasibility of opposed rows |
| 来源 | [第 5 章 P2-09](Chapter5Coverage.md#opposed-rows) · 第 5.2.6 节双圆盘约束的项目补充 |
| 数学假设 | 输入半宽和转向幅值系数非负，公共加速度系数非正。 |
| 数学结论 | 每行分别有解当且仅当 M + kW ≥ 0。 |
| Lean 声明 | [`SafeAutonomyCBF.OpposedRows.individual_iff`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean#L108) |
| 适用限制 | 此处允许按行选择不同指令。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-040"></a>

### CON-040 · 相反转向约束联合可行的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint feasibility of opposed rows |
| 来源 | [第 5 章 P2-09](Chapter5Coverage.md#opposed-rows) · 第 5.2.6 节双圆盘约束的项目补充 |
| 数学假设 | 两个输入半宽非负，公共加速度系数非正。 |
| 数学结论 | 存在同时满足两行的输入当且仅当 M ≥ 0。 |
| Lean 声明 | [`SafeAutonomyCBF.OpposedRows.joint_iff`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean#L120) |
| 适用限制 | 结论依赖共同基准项及相反转向系数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-041"></a>

### CON-041 · 各自可行但联合不可行的精确区间

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact interval of conflicting separate witnesses |
| 来源 | [第 5 章 P2-09](Chapter5Coverage.md#opposed-rows) · 第 5.2.6 节双圆盘约束的项目补充 |
| 数学假设 | 输入半宽和转向幅值系数非负，公共加速度系数非正。 |
| 数学结论 | 分别可行且联合不可行当且仅当 −kW ≤ M < 0。 |
| Lean 声明 | [`SafeAutonomyCBF.OpposedRows.conflict_iff`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean#L133) |
| 适用限制 | 转向系数或转向半宽为零时区间为空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-042"></a>

### CON-042 · 共同残差增量的可行阈值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Threshold for an equal residual shift |
| 来源 | [第 5 章 P2-09](Chapter5Coverage.md#opposed-rows) · 第 5.2.6 节双圆盘约束的项目补充 |
| 数学假设 | 两个输入半宽非负，公共加速度系数非正，给两条硬行同时加 s。 |
| 数学结论 | 改变后的共同输入集合非空当且仅当 s ≥ −M。 |
| Lean 声明 | [`SafeAutonomyCBF.OpposedRows.joint_shift_iff`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean#L141) |
| 适用限制 | 改变硬行后须重新验证安全含义，调节 CLF 松弛不会产生此增量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="con-043"></a>

### CON-043 · 保持硬行时改变加速度界的精确条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Braking authority with both residuals fixed |
| 来源 | [第 5 章 P2-09](Chapter5Coverage.md#opposed-rows) · 第 5.2.6 节双圆盘约束的项目补充 |
| 数学假设 | 保留以 −A 为参照的残差，转向半宽与新加速度半宽 B 非负，加速度系数 n 非正。 |
| 数学结论 | 新盒上联合可行当且仅当 M + (−n)(B−A) ≥ 0。 |
| Lean 声明 | [`SafeAutonomyCBF.OpposedRows.brake_bound_iff`](../ILeanSafeAutonomyCBF/Constraints/OpposedRows.lean#L147) |
| 适用限制 | 改变输入界的逐点比较不保证未来的决策或实际硬件可用性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-045"></a>

### SD-045 · 分段恒定制动后的速度

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Speed after held braking |
| 来源 | [第 5 章 P2-10](Chapter5Coverage.md#braking-loss) · 第 5.2.6 节保守性比较的项目补充 |
| 数学假设 | 步长 h > 0，制动量 bᵢ 非负，各段满足恒加速度运动的精确递推。 |
| 数学结论 | vₙ 等于初速减去 h 乘以前 n 段制动量之和。 |
| Lean 声明 | [`SafeAutonomyCBF.BrakingLoss.Run.speed_sum`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean#L40) |
| 适用限制 | 速度有符号，未强制停车或禁止倒退。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-046"></a>

### SD-046 · 制动造成的位移损失恒等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Weighted displacement loss under held braking |
| 来源 | [第 5 章 P2-10](Chapter5Coverage.md#braking-loss) · 第 5.2.6 节保守性比较的项目补充 |
| 数学假设 | 从相同初态出发，比较匀速参考与等步长 h 的制动递推。 |
| 数学结论 | 少走的有向位移为 h² ∑ᵢ₌₀ⁿ⁻¹ (n − i − 1/2)bᵢ。 |
| Lean 声明 | [`SafeAutonomyCBF.BrakingLoss.Run.distance_sum`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean#L49) |
| 适用限制 | 半个步长来自本段的速度变化。若出现倒退，位移不等于路程。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-047"></a>

### SD-047 · 非负制动下的速度上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Speed bounded by initial speed |
| 来源 | [第 5 章 P2-10](Chapter5Coverage.md#braking-loss) · 第 5.2.6 节保守性比较的项目补充 |
| 数学假设 | 正步长的制动递推，各段制动量非负。 |
| 数学结论 | 任意采样点的有向速度不超过初速。 |
| Lean 声明 | [`SafeAutonomyCBF.BrakingLoss.Run.speed_le`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean#L62) |
| 适用限制 | 速度下界需要另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-048"></a>

### SD-048 · 匀速参考给出的位移上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Coasting position as an upper bound |
| 来源 | [第 5 章 P2-10](Chapter5Coverage.md#braking-loss) · 第 5.2.6 节保守性比较的项目补充 |
| 数学假设 | 固定步长 h > 0，每段制动量 bᵢ ≥ 0，位置与速度按恒加速度 −bᵢ 精确递推。匀速参考与制动轨迹的初始位置和速度相同。 |
| 数学结论 | 任意采样点的位置不超过 x₀ + nhv₀。 |
| Lean 声明 | [`SafeAutonomyCBF.BrakingLoss.Run.distance_le`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean#L69) |
| 适用限制 | 只涉及纵向递推，不能直接推出避障安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-049"></a>

### SD-049 · 达到匀速位置的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality with coasting at a sample |
| 来源 | [第 5 章 P2-10](Chapter5Coverage.md#braking-loss) · 第 5.2.6 节保守性比较的项目补充 |
| 数学假设 | 正步长、逐段非负制动与精确运动递推。 |
| 数学结论 | 第 n 个采样点与匀速参考等位，当且仅当前 n 段制动量全为零。 |
| Lean 声明 | [`SafeAutonomyCBF.BrakingLoss.Run.distance_iff`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean#L77) |
| 适用限制 | 包含 n = 0 的空前缀。允许正向加速时须重审。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-050"></a>

### SD-050 · 严格落后于匀速参考的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict displacement loss criterion |
| 来源 | [第 5 章 P2-10](Chapter5Coverage.md#braking-loss) · 第 5.2.6 节保守性比较的项目补充 |
| 数学假设 | 正步长、逐段非负制动与精确运动递推。 |
| 数学结论 | 严格落后当且仅当前 n 段至少一次制动量为正。 |
| Lean 声明 | [`SafeAutonomyCBF.BrakingLoss.Run.distance_lt_iff`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean#L99) |
| 适用限制 | 不要求比较两种控制策略的目标函数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-051"></a>

### SD-051 · 加速度能量为零的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero acceleration effort criterion |
| 来源 | [第 5 章 P2-10](Chapter5Coverage.md#braking-loss) · 第 5.2.6 节保守性比较的项目补充 |
| 数学假设 | 每段长 h > 0，记录实际制动递推的输入。 |
| 数学结论 | 前 n 段 h 乘加速度平方之和为零，当且仅当前 n 段制动量全为零。 |
| Lean 声明 | [`SafeAutonomyCBF.BrakingLoss.Run.energy_iff`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean#L106) |
| 适用限制 | 不计转向和 CLF 松弛代价，不代表实际燃料消耗。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sd-052"></a>

### SD-052 · 统一制动上界给出的位置下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower position bound under a uniform braking cap |
| 来源 | [第 5 章 P2-10](Chapter5Coverage.md#braking-loss) · 第 5.2.6 节保守性比较的项目补充 |
| 数学假设 | 等步长制动递推的每段制动量均不超过 c。 |
| 数学结论 | 第 n 个采样点相对匀速参考的位移损失不超过 (nh)²c/2。 |
| Lean 声明 | [`SafeAutonomyCBF.BrakingLoss.Run.distance_lower`](../ILeanSafeAutonomyCBF/SampledData/BrakingLoss.lean#L124) |
| 适用限制 | 这是最坏情况上界。更精确的比较可用加权恒等式。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 6 章的解延拓条件

<a id="dyn-027"></a>

### DYN-027 · 按有限时间窗拼接可重启的局部解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuation with a common lifetime on each time window |
| 来源 | [第 6 章 · 定理 6.1 与 6.4 的全时解存在性](Chapter6Coverage.md#adaptive-existence) |
| 数学假设 | 每个单位时间窗内，从域内任一状态和任一时刻可解至少相同正时长。每条有限重启解留在域内，初态在域内。 |
| 数学结论 | 从给定时刻与初态出发，存在覆盖整个未来半轴的解。 |
| Lean 声明 | [`SafeAutonomyCBF.hasSolutionFrom_of_local_steps`](../ILeanSafeAutonomyCBF/Dynamics/LocalGrowth.lean#L30) |
| 适用限制 | 步长可以随时间窗变化。逐点局部存在本身不能保证拼接覆盖任意有限时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-028"></a>

### DYN-028 · 局部 Lipschitz 与分时段线性增长推出前向完备

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward completeness from local Lipschitz continuity and linear growth |
| 来源 | [第 6 章 · 定理 6.1 与 6.4 的全时解存在性](Chapter6Coverage.md#adaptive-existence) |
| 数学假设 | 状态空间闭球紧，向量场关于时间与状态联合局部 Lipschitz，任意未来长度为 2 的时间窗内有统一的状态线性增长界。 |
| 数学结论 | 从指定时刻的每个状态出发，至少有一条全时解。 |
| Lean 声明 | [`SafeAutonomyCBF.isForwardCompleteFrom_of_linearGrowth`](../ILeanSafeAutonomyCBF/Dynamics/LocalGrowth.lean#L106) |
| 适用限制 | 增长常数可随时间窗变化。需检查闭环向量场，反馈本身的增长界不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="dyn-029"></a>

### DYN-029 · 紧集内有限段保持推出全时解存在

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global existence by trapping finite solutions in a compact set |
| 来源 | [第 6 章 · 定理 6.1 与 6.4 的全时解存在性](Chapter6Coverage.md#adaptive-existence) |
| 数学假设 | 状态空间闭球紧，联合场局部 Lipschitz。给定紧集，每次从其中重启的任意有限段解均留在其中。 |
| 数学结论 | 从指定起点和紧集内的指定状态出发，存在一条全时解。 |
| Lean 声明 | [`SafeAutonomyCBF.hasSolutionFrom_of_compact`](../ILeanSafeAutonomyCBF/Dynamics/LocalGrowth.lean#L127) |
| 适用限制 | 结论限于该初始集合。只对已经存在的全时解证明不变性，不能代替有限段保持。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 参数自适应控制障碍函数 PACBF

<a id="pacbf-001"></a>

### PACBF-001 · 时变非负罚权下的单层保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation with a nonnegative time-dependent weight |
| 来源 | [第 6 章 · 式 (6.6) 带权比较](Chapter6Coverage.md#weights) |
| 数学假设 | 闭段内有相对导数，初值非负，负值处增益非正，罚权逐时非负，导数加带权增益逐时非负。 |
| 数学结论 | 该标量在全段非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.weighted_nonneg`](../ILeanSafeAutonomyCBF/Adaptive/WeightedChain.lean#L22) |
| 适用限制 | 允许零权与切换，未推出严格正性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-002"></a>

### PACBF-002 · 带权递推的倒序非负性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Backward propagation through a weighted chain |
| 来源 | [第 6 章 · 式 (6.6) 带权比较](Chapter6Coverage.md#weights) |
| 数学假设 | 各受约束层有相对导数和非负初值，满足带权递推、增益负侧符号和罚权非负，末层非负。 |
| 数学结论 | 所有较低层在整个闭段非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.weightedChain_nonneg`](../ILeanSafeAutonomyCBF/Adaptive/WeightedChain.lean#L36) |
| 适用限制 | 零阶时结论为空量词。输出安全还需正阶数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-003"></a>

### PACBF-003 · 展开行与真实末行一致的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact matching of the expanded PACBF row |
| 来源 | [第 6 章 · 式 (6.12)–(6.14) 的展开核对](Chapter6Coverage.md#rows) |
| 数学假设 | 固定增广状态、末层权重及独立于控制的余项，比较全部环境输入。 |
| 数学结论 | 逐输入相等当且仅当余项等于联合漂移扣除显式项的差，且控制系数作用于每一输入的结果一致。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.printed_eq_value_iff`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L169) |
| 适用限制 | 用零决策分离常数项。仅在受限输入集比较时不能照搬必要性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-004"></a>

### PACBF-004 · 同一增益下省略末层权重的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | When dropping the last weight preserves the row |
| 来源 | [第 6 章 · 式 (6.12)–(6.14) 的展开核对](Chapter6Coverage.md#rows) |
| 数学假设 | 相同下层递推、增益、余项及决策，仅将末层权重换成一。 |
| 数学结论 | 残差相等当且仅当原权重为一或末层增益值为零。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.unweighted_eq_printed_iff`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L191) |
| 适用限制 | 判定的是数值相等。未排除重选增益或个别点同号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-005"></a>

### PACBF-005 · 实际共同决策给出上确界下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | An executed decision witnesses the supremum bound |
| 来源 | [第 6 章 · 定义 6.1 的控制量词](Chapter6Coverage.md#selection) |
| 数学假设 | 同一对控制满足物理输入、全部辅助约束和所选末行。 |
| 数学结论 | 该点在共同决策域上的扩展实数上确界非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.sup_nonneg_of_mem`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L198) |
| 适用限制 | 逆命题需要取值条件，且逐点选取不蕴含反馈正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-006"></a>

### PACBF-006 · 紧决策域上的共同最大化输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | An admissible maximum on a compact joint domain |
| 来源 | [第 6 章 · 定义 6.1 的控制量词](Chapter6Coverage.md#selection) |
| 数学假设 | 给定起点为 $a$ 的定义 6.1 行证书，$a\le t$，状态在主链交集中，末权重非负，联合决策域紧，末行在该域连续。 |
| 数学结论 | 存在满足末行的共同输入，且在原联合决策域上达到最大值。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.exists_isMaxOn`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L205) |
| 适用限制 | 紧性不是定义 6.1 的默认前提。未给出连续选取。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-007"></a>

### PACBF-007 · 增广安全集的原输出与罚权

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical output and penalties of a safe augmented state |
| 来源 | [第 6 章 · 式 (6.7)–(6.11) 辅助初值](Chapter6Coverage.md#initial) |
| 数学假设 | 阶数为正，主链与所有辅助链的初始层至末层之前均非负。 |
| 数学结论 | 原输出和全部动态罚权非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.safe_outputs`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L219) |
| 适用限制 | 末层参数需另外指定。只假设物理安全集成员不足以调用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-008"></a>

### PACBF-008 · 辅助高阶安全集沿解保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Auxiliary HOCBF levels along a joint solution |
| 来源 | [第 6 章 · 式 (6.7)–(6.11) 辅助初值](Chapter6Coverage.md#initial) |
| 数学假设 | 给定行证书和闭段增广解，辅助高阶初值齐全，增益满足负侧符号，实际联合决策逐时满足式 (6.11) 与输入域。 |
| 数学结论 | 各辅助输出的全部受约束层沿该段保持非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.aux_on`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L241) |
| 适用限制 | 仅有罚权初始为正一般不足，见反例 118。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-009"></a>

### PACBF-009 · 沿实际增广解保持主链交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Plant chain safety on a joint solution |
| 来源 | [第 6 章 · 定理 6.1 的条件版](Chapter6Coverage.md#safety) |
| 数学假设 | 正阶主链逐层可微、低阶输入项消失、初始层齐全，增益满足符号条件，所有实际权重和真实末行非负。 |
| 数学结论 | 给定闭段解保持式 (6.7) 的所有约束。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Regular.region_on`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L250) |
| 适用限制 | 这一层直接假定罚权非负。辅助证明由上层接口组合。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-010"></a>

### PACBF-010 · 受真实末行支配的闭段安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Interval safety via an implemented lower bound |
| 来源 | [第 6 章 · 定理 6.1 的条件版](Chapter6Coverage.md#safety) |
| 数学假设 | 完整初值、正则性与符号条件成立，沿闭段解逐时执行给定证书的约束，末权重非负，执行行不超过真实末行。 |
| 数学结论 | 主链与辅助链在整个闭段保持安全。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.mem_on_of_le`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L305) |
| 适用限制 | 只需沿实际决策比较，不能用未执行的可行输入代替。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-011"></a>

### PACBF-011 · 定理 6.1 的有限区间版

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-interval PACBF safety |
| 来源 | [第 6 章 · 定理 6.1 的条件版](Chapter6Coverage.md#safety) |
| 数学假设 | 递归行证书、完整增广初值、正则性和符号条件成立，闭段解逐时执行同一对合规决策，末权重非负。 |
| 数学结论 | 给定解全段属于增广安全集。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.mem_on`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L316) |
| 适用限制 | 不保证解能延拓到区间之外。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-012"></a>

### PACBF-012 · 定理 6.1 的递归行前向不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance for the recursive PACBF row |
| 来源 | [第 6 章 · 定理 6.1 的条件版](Chapter6Coverage.md#safety) |
| 数学假设 | 递归行证书、正则性、符号条件及非负末权重成立，所有安全起点的全时解逐时执行真实联合约束。 |
| 数学结论 | 增广安全集从指定时刻起前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.forwardInvariant`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L326) |
| 适用限制 | 量化已有全时解，不从上确界推出控制器或全局解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-013"></a>

### PACBF-013 · 末层权重全称量词的零值判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reduction of universal terminal weights to zero |
| 来源 | [第 6 章 · 定义 6.1 的控制量词](Chapter6Coverage.md#selection) |
| 数学假设 | 阶数为正，状态在主链交集内，末增益在非负射线上为 Class K，决策域固定。 |
| 数学结论 | 真实末行对所有非负末权重的上确界非负，当且仅当零权时上确界非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.sup_all_iff_zero`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L338) |
| 适用限制 | 仅比较上确界，不能删除执行条件。依赖状态与下层不随该参数改变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-014"></a>

### PACBF-014 · 物理轨迹投影与罚权安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection to the physical trajectory and penalty bounds |
| 来源 | [第 6 章 · 定理 6.1 的条件版](Chapter6Coverage.md#safety) |
| 数学假设 | 递归行闭段安全性的全部假设成立。 |
| 数学结论 | 投影是使用同一辅助历史的物理闭环解，且原障碍和各动态罚权全段非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.project_on`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L352) |
| 适用限制 | 未从任意物理初值构造辅助历史或全局解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-015"></a>

### PACBF-015 · 执行行下界给出的全时保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance via a lower bound along solutions |
| 来源 | [第 6 章 · 定理 6.1 的条件版](Chapter6Coverage.md#safety) |
| 数学假设 | 给定行证书、正则性、符号条件与非负末权重，实际行沿所有安全起点全时解非负且不高于真实末行，执行联合约束。 |
| 数学结论 | 全部增广安全条件沿这些解保持。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.forwardInvariant_of_le`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L366) |
| 适用限制 | 无需在未执行决策上逐点相等。上确界本身不足以代替执行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-016"></a>

### PACBF-016 · 定理 6.1 的原书展开行条件版

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Conditional invariance for the printed PACBF expansion |
| 来源 | [第 6 章 · 定理 6.1 的条件版](Chapter6Coverage.md#safety) |
| 数学假设 | 式 (6.12) 证书成立，余项和输入系数匹配，具备主链正则性、符号条件及非负末权重，实际反馈沿所有增广安全起点全时解满足式 (6.14)。 |
| 数学结论 | 主链和各辅助链的联合安全集前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsBookPACBFWith.forwardInvariant`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L380) |
| 适用限制 | 原书省略的余项须独立核验，不能由式 (6.13) 自动代入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-017"></a>

### PACBF-017 · 连续罚权的有限区间上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Prefix bounds for a continuous weight |
| 来源 | [第 6 章 · 定理 6.2 的带权严格比较](Chapter6Coverage.md#strict-comparison) |
| 数学假设 | 罚权在起点以后的闭射线上连续。 |
| 数学结论 | 每个有限前缀上都存在实数上界。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.boundedWeight_of_continuousOn`](../ILeanSafeAutonomyCBF/Adaptive/WeightSelection.lean#L30) |
| 适用限制 | 上界可以依赖终点，亦未要求罚权非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-018"></a>

### PACBF-018 · 带权标量不等式的指数下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential lower bound with a weight ceiling |
| 来源 | [第 6 章 · 定理 6.2 的带权严格比较](Chapter6Coverage.md#strict-comparison) |
| 数学假设 | 闭段上标量非负且有相对导数，增益在非负侧满足 $\alpha(x)\le Lx$，$0\le p\le M$，$L,M>0$，实际行非负。 |
| 数学结论 | $y(t)\ge e^{-ML(t-a)}y(a)$。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.weighted_exp_lower_on`](../ILeanSafeAutonomyCBF/Adaptive/WeightSelection.lean#L39) |
| 适用限制 | 采用指定的斜率和权重上界。初值为零时只给非负性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-019"></a>

### PACBF-019 · 局部有界罚权排除首次触零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Excluding first contact with bounded weights |
| 来源 | [第 6 章 · 定理 6.2 的带权严格比较](Chapter6Coverage.md#strict-comparison) |
| 数学假设 | 闭段上初值严格正，有相对导数，增益在非负射线上为项目 Class K，罚权非负且有上界，实际行逐时非负。 |
| 数学结论 | 标量在整段严格正，无需预设整段非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.positive_on`](../ILeanSafeAutonomyCBF/Adaptive/WeightSelection.lean#L60) |
| 适用限制 | 不要求末罚权连续。仅逐点有限不足，见反例 119。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-020"></a>

### PACBF-020 · 正水平处的最小罚权判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Least admissible weight at a positive level |
| 来源 | [第 6 章 · 定理 6.2 的标量选权](Chapter6Coverage.md#weight-choice) |
| 数学假设 | 当前水平 $x>0$，增益在非负射线上为项目 Class K，实际导数为 $v$。 |
| 数学结论 | $\max(0,-v/\alpha(x))\le c$ 当且仅当 $c\ge0$ 且 $v+c\alpha(x)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.requiredWeight_le_iff`](../ILeanSafeAutonomyCBF/Adaptive/WeightSelection.lean#L106) |
| 适用限制 | 零水平必须分开判断。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-021"></a>

### PACBF-021 · 非负水平处的选权存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise existence including the zero level |
| 来源 | [第 6 章 · 定理 6.2 的标量选权](Chapter6Coverage.md#weight-choice) |
| 数学假设 | 当前水平非负，增益在非负射线上为项目 Class K。 |
| 数学结论 | 存在满足实际行的非负罚权，当且仅当水平严格正或导数非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.exists_weight_iff`](../ILeanSafeAutonomyCBF/Adaptive/WeightSelection.lean#L113) |
| 适用限制 | 只在当前点选参数，不保证辅助系统能实现。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-022"></a>

### PACBF-022 · 一致受限选权的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform weight ceiling criterion |
| 来源 | [第 6 章 · 定理 6.2 的标量选权](Chapter6Coverage.md#weight-choice) |
| 数学假设 | 给定时间集合、正水平轨迹、指定速度、项目 Class K 增益和实数上限 $M$。 |
| 数学结论 | 存在逐时落在 $[0,M]$ 的可行罚权，当且仅当每一点的最小罚权均不超过 $M$。此时常数 $M$ 也可用。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.bounded_selection_iff`](../ILeanSafeAutonomyCBF/Adaptive/WeightSelection.lean#L124) |
| 适用限制 | 未由闭性推断存在这样的 $M$。空时间集的两侧均空真。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-023"></a>

### PACBF-023 · 最小罚权沿正轨迹连续

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of the least admissible weight |
| 来源 | [第 6 章 · 定理 6.2 的标量选权](Chapter6Coverage.md#weight-choice) |
| 数学假设 | 给定集合上水平严格正，水平和指定速度连续，增益在非负射线上为项目 Class K。 |
| 数学结论 | 沿轨迹逐点算出的最小非负罚权连续。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.continuousOn_requiredWeight`](../ILeanSafeAutonomyCBF/Adaptive/WeightSelection.lean#L138) |
| 适用限制 | 不含零水平，不保证一致有界或可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-024"></a>

### PACBF-024 · 闭段上的严格常数选权

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Constant weight with strict slack on a compact segment |
| 来源 | [第 6 章 · 定理 6.2 的标量选权](Chapter6Coverage.md#weight-choice) |
| 数学假设 | 闭段上给定正水平，水平与速度连续，增益在非负射线上为项目 Class K。 |
| 数学结论 | 存在正常数使速度加带权增益在整段严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.exists_constant_weight`](../ILeanSafeAutonomyCBF/Adaptive/WeightSelection.lean#L154) |
| 适用限制 | 可用于独立给定的速度函数，不自动建立速度与水平的导数关系。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-025"></a>

### PACBF-025 · 定理 6.2 的单层连续选权等价式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict positivity and continuous scalar selection |
| 来源 | [第 6 章 · 定理 6.2 的标量选权](Chapter6Coverage.md#weight-choice) |
| 数学假设 | 闭射线上初值严格正，标量有连续的相对导数，增益在非负射线上为项目 Class K。 |
| 数学结论 | 全程严格正当且仅当存在一个全程连续、非负的罚权满足实际微分不等式。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.positive_iff_continuous_weight`](../ILeanSafeAutonomyCBF/Adaptive/WeightSelection.lean#L173) |
| 适用限制 | 仅适用于可自由选择的标量乘子。没有要求一个全时常数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-026"></a>

### PACBF-026 · 有限区间逐层构造正常数罚权

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Constructing positive constants at each order |
| 来源 | [第 6 章 · 定理 6.2 的高阶常数选权](Chapter6Coverage.md#constant-chain) |
| 数学假设 | 标量轨迹全局具有 $m$ 阶连续导数，在指定闭段严格正，各层取恒等增益。 |
| 数学结论 | 可选一族正常数，使每个 $j<m$ 的递推量在实线上可微，且每个 $j\le m$ 的递推量在指定闭段严格正。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.exists_constantChain`](../ILeanSafeAutonomyCBF/Adaptive/ConstantChain.lean#L37) |
| 适用限制 | 常数依赖轨迹和时域，尚须单独验证辅助动力学。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-027"></a>

### PACBF-027 · 常数罚权下的高阶严格保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict propagation with constant weights |
| 来源 | [第 6 章 · 定理 6.2 的高阶常数选权](Chapter6Coverage.md#constant-chain) |
| 数学假设 | 恒等增益，闭段内末行非负，其下各层初值严格正且全局可微，各权重非负。 |
| 数学结论 | 所有受约束层在该段严格正。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.positive_of_constantChain`](../ILeanSafeAutonomyCBF/Adaptive/ConstantChain.lean#L78) |
| 适用限制 | 不要求末行严格。结论针对标量时间递推。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-028"></a>

### PACBF-028 · 定理 6.2 的闭段高阶常数选权等价式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-horizon equivalence for scalar derivative chains |
| 来源 | [第 6 章 · 定理 6.2 的高阶常数选权](Chapter6Coverage.md#constant-chain) |
| 数学假设 | 正阶 $m$、有序闭段和全局 $C^m$ 标量轨迹，恒等增益。 |
| 数学结论 | 输出全段严格正当且仅当可选各层正常数，使低阶量可微、起点各层严格正且末行全段非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.positive_iff_exists_constantChain`](../ILeanSafeAutonomyCBF/Adaptive/ConstantChain.lean#L100) |
| 适用限制 | 没有把所有时域的存在量词交换为一组全时参数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-029"></a>

### PACBF-029 · 动态罚权沿联合解的连续性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of dynamic weights along joint solutions |
| 来源 | [第 6 章 · 定理 6.2 的增广轨迹上的条件版](Chapter6Coverage.md#joint-strict) |
| 数学假设 | 定义 6.1 的固定见证证书、给定闭段联合解、所选罚权属于辅助系统。 |
| 数学结论 | 该动态罚权沿联合解连续。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.weight_continuousOn`](../ILeanSafeAutonomyCBF/Adaptive/Strict.lean#L32) |
| 适用限制 | 末层代数罚权没有辅助状态，不能据此推导连续性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-030"></a>

### PACBF-030 · 增广系统中指定层的严格保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict preservation of one selected PACBF level |
| 来源 | [第 6 章 · 定理 6.2 的增广轨迹上的条件版](Chapter6Coverage.md#joint-strict) |
| 数学假设 | 给定执行行的定义 6.1 固定见证证书 `IsPACBFWith` 和闭段联合解。联合初值完整，所选层 $j<m$ 初值严格正，链正则、符号合格。末罚权非负，$j+1=m$ 时还须在闭段有上界。实际联合输入逐时准入且满足执行行，该行沿实际决策不超过真实行。 |
| 数学结论 | 给定闭段解的指定层始终严格正。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.level_pos_on_of_le`](../ILeanSafeAutonomyCBF/Adaptive/Strict.lean#L46) |
| 适用限制 | 执行行沿实际决策不超过真实行。其他层只要求初值非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-031"></a>

### PACBF-031 · 定理 6.2 的物理严格安全充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict physical safety along an augmented solution |
| 来源 | [第 6 章 · 定理 6.2 的增广轨迹上的条件版](Chapter6Coverage.md#joint-strict) |
| 数学假设 | 给定真实行的定义 6.1 固定见证证书 `IsPACBFWith`、全时解与完整联合初值。原障碍初值严格正，递推正则、符号合格，末权非负且实际控制逐时准入并满足真实行。一阶时要求末权在每个有限前缀有界。 |
| 数学结论 | 原物理障碍沿给定解全时严格正。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.physical_pos`](../ILeanSafeAutonomyCBF/Adaptive/Strict.lean#L77) |
| 适用限制 | 二阶及更高阶由第一动态罚权的连续性取得所需界。没有证明全局解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-032"></a>

### PACBF-032 · 定理 6.2 的固定增广轨迹选权等价式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuous terminal selection on a fixed augmented path |
| 来源 | [第 6 章 · 定理 6.2 的增广轨迹上的条件版](Chapter6Coverage.md#joint-strict) |
| 数学假设 | 给定真实行的定义 6.1 固定见证证书 `IsPACBFWith`、全时联合解和逐时准入的联合决策。辅助初值完整，各主链受约束层起点严格正，链正则、符号合格，末层未加权导数沿解连续。 |
| 数学结论 | 主链各受约束层全时严格正，当且仅当存在连续非负末罚权使实际行逐时成立。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.strict_iff`](../ILeanSafeAutonomyCBF/Adaptive/Strict.lean#L95) |
| 适用限制 | 固定动态罚权及实际输入。高阶时左侧要求所有受约束层严格正，强于只要求物理障碍严格正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-033"></a>

### PACBF-033 · 补偿权重保持逐点代价比例

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Proportional calibrated costs |
| 来源 | [第 6 章 · 式 (6.16)–(6.17) 与 (6.21)–(6.22)](Chapter6Coverage.md#objective63) |
| 数学假设 | 两组目标满足 Matches，各项系数按同一正数 k 换算。 |
| 数学结论 | 任一决策的归一化代价等于原代价的 k 倍。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Objective.Matches.normalized_eq`](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L98) |
| 适用限制 | 未补偿时最优点可以改变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-034"></a>

### PACBF-034 · 补偿后逐点极小值点等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise minimizers under calibration |
| 来源 | [第 6 章 · 式 (6.16)–(6.17) 与 (6.21)–(6.22)](Chapter6Coverage.md#objective63) |
| 数学假设 | 系数已匹配，使用同一决策集合。 |
| 数学结论 | 归一化前后的 IsMinOn 等价。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Objective.Matches.isMinOn_iff`](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L106) |
| 适用限制 | 不保证存在极小值点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-035"></a>

### PACBF-035 · 严格递增不足以保证二次目标

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict increase does not imply quadraticity |
| 来源 | [第 6 章 · 式 (6.16)–(6.17) 与 (6.21)–(6.22)](Chapter6Coverage.md#objective63) |
| 数学假设 | 在非负半轴考察严格递增的物理代价。 |
| 数学结论 | 存在这样的代价，其与实数范数的复合不具有二次表示。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Objective.strictMono_not_quadratic`](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L114) |
| 适用限制 | 仅排除由严格单调直接推出二次性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-036"></a>

### PACBF-036 · 增广原始目标的二次性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic augmented running cost |
| 来源 | [第 6 章 · 式 (6.16)–(6.17) 与 (6.21)–(6.22)](Chapter6Coverage.md#objective63) |
| 数学假设 | 物理项有连续双线性、线性和常数表示。 |
| 数学结论 | 式 (6.21) 的联合被积函数有二次表示。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Objective.quadratic_raw`](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L157) |
| 适用限制 | 不涉及输入集几何或凸性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-037"></a>

### PACBF-037 · 归一化目标的二次性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic normalized running cost |
| 来源 | [第 6 章 · 式 (6.16)–(6.17) 与 (6.21)–(6.22)](Chapter6Coverage.md#objective63) |
| 数学假设 | 物理项有二次表示，尺度为固定数据。 |
| 数学结论 | 式 (6.22) 的联合被积函数有二次表示。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Objective.quadratic_normalized`](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L163) |
| 适用限制 | 作为归一化使用须另查尺度严格正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-038"></a>

### PACBF-038 · 构造保留最优点的归一化权重

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Construction of compensating weights |
| 来源 | [第 6 章 · 式 (6.16)–(6.17) 与 (6.21)–(6.22)](Chapter6Coverage.md#objective63) |
| 数学假设 | 目标正，原辅助及松弛权重正，末项权重非负，物理项严格递增，尺度正。 |
| 数学结论 | 构造满足 Valid 的归一化数据，并以总质量倒数建立 Matches。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Objective.compensate_spec`](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L185) |
| 适用限制 | 原始物理项的系数为 1。参考上确界另行核查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-039"></a>

### PACBF-039 · 物理归一化项的上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Upper bound for normalized effort |
| 来源 | [第 6 章 · 式 (6.16)–(6.17) 与 (6.21)–(6.22)](Chapter6Coverage.md#objective63) |
| 数学假设 | 权重和尺度有效，物理除数是指定集上的上确界，输入属于该集。 |
| 数学结论 | 物理归一化项不超过 1。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Objective.effort_le_one`](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L212) |
| 适用限制 | 不能用作辅助量的硬上界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-040"></a>

### PACBF-040 · 增广积分目标的正比例关系

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Scaling of integrated objectives |
| 来源 | [第 6 章 · 式 (6.16)–(6.17) 与 (6.21)–(6.22)](Chapter6Coverage.md#objective63) |
| 数学假设 | 固定时间范围，逐项系数按常正数匹配。 |
| 数学结论 | 归一化积分等于原积分的同一正倍数。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.TimedProblem.cost_normalized_eq`](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L287) |
| 适用限制 | 优化域上的可积性由另一接口要求。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-041"></a>

### PACBF-041 · 补偿后增广最优过程等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Optimal processes under calibration |
| 来源 | [第 6 章 · 式 (6.16)–(6.17) 与 (6.21)–(6.22)](Chapter6Coverage.md#objective63) |
| 数学假设 | 同一增广问题，两组权重和尺度满足 Matches。 |
| 数学结论 | 给定过程的两种积分最优性等价，包含可行和可积条件。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.TimedProblem.optimal_normalized_iff`](../ILeanSafeAutonomyCBF/Adaptive/Objective.lean#L294) |
| 适用限制 | 不推出逐点贪心选择的全程最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-042"></a>

### PACBF-042 · 辅助输入界的三个符号分支

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Signed scalar auxiliary bound |
| 来源 | [第 6 章 · 式 (6.18)–(6.20)](Chapter6Coverage.md#tracking63) |
| 数学假设 | 给定漂移余量 d、输入系数 g 和实输入 ν。 |
| 数学结论 | 按系数符号分支的界等价于 d+gν 非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.auxBound_iff`](../ILeanSafeAutonomyCBF/Adaptive/Tracking.lean#L29) |
| 适用限制 | 负号对应上界，零系数须单查漂移。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-043"></a>

### PACBF-043 · 标量辅助界与高阶行等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Scalar auxiliary bound for an HOCBF chain |
| 来源 | [第 6 章 · 式 (6.18)–(6.20)](Chapter6Coverage.md#tracking63) |
| 数学假设 | 标量输入、自治输出和有效的高阶链，时刻在证书范围内。 |
| 数学结论 | 辅助输入合格当且仅当满足输入集和带符号标量界。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.mem_auxInputs_iff`](../ILeanSafeAutonomyCBF/Adaptive/Tracking.lean#L48) |
| 适用限制 | 共享输入时各行须同时满足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-044"></a>

### PACBF-044 · 无界单通道辅助行可实取

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment on a free scalar channel |
| 来源 | [第 6 章 · 式 (6.18)–(6.20)](Chapter6Coverage.md#tracking63) |
| 数学假设 | 给定起点为 $a$ 的辅助输出高阶链证书 `HasHOCBFChain`，$a\le t$，标量辅助输入集为全空间。 |
| 数学结论 | 存在一个允许的辅助输入使该行成立。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.auxInputs_nonempty`](../ILeanSafeAutonomyCBF/Adaptive/Tracking.lean#L59) |
| 适用限制 | 不同时处理其他行及主障碍约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-045"></a>

### PACBF-045 · 移动跟踪误差的可微性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Differentiability of tracking error |
| 来源 | [第 6 章 · 式 (6.18)–(6.20)](Chapter6Coverage.md#tracking63) |
| 数学假设 | 每个链坐标在给定状态可微。 |
| 数学结论 | 由固定反馈系数及目标构成的末坐标误差可微。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.differentiableAt_trackingError`](../ILeanSafeAutonomyCBF/Adaptive/Tracking.lean#L93) |
| 适用限制 | 正反馈系数是否足以稳定需要另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-046"></a>

### PACBF-046 · 平方误差的松弛行展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Expansion of the tracking CLF row |
| 来源 | [第 6 章 · 式 (6.18)–(6.20)](Chapter6Coverage.md#tracking63) |
| 数学假设 | 误差函数在辅助状态可微。 |
| 数学结论 | 式 (6.20) 的左端为两倍误差乘误差导数，再加衰减率乘误差平方。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.trackingCLF_value`](../ILeanSafeAutonomyCBF/Adaptive/Tracking.lean#L118) |
| 适用限制 | 移动目标的导数必须计入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-047"></a>

### PACBF-047 · 跟踪行输入系数退化判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Degeneracy of the tracking input coefficient |
| 来源 | [第 6 章 · 式 (6.18)–(6.20)](Chapter6Coverage.md#tracking63) |
| 数学假设 | 误差函数在辅助状态可微。 |
| 数学结论 | 平方误差的输入线性映射为零，当且仅当误差为零或误差的输入映射为零。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.trackingCLF_lieG_eq_zero_iff`](../ILeanSafeAutonomyCBF/Adaptive/Tracking.lean#L128) |
| 适用限制 | 不能在精确跟踪点直接除以该系数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-048"></a>

### PACBF-048 · 沿辅助解的平方误差导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Tracking Lyapunov derivative on a solution |
| 来源 | [第 6 章 · 式 (6.18)–(6.20)](Chapter6Coverage.md#tracking63) |
| 数学假设 | 给定辅助闭环解，所考察时刻的误差可微。 |
| 数学结论 | 沿解平方误差导数等于 CLF 行减去衰减项。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.trackingCLF_hasDerivWithinAt`](../ILeanSafeAutonomyCBF/Adaptive/Tracking.lean#L146) |
| 适用限制 | 沿既有解计算，不提供解的存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-049"></a>

### PACBF-049 · 自由松弛的最小平方代价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Smallest squared tracking slack |
| 来源 | [第 6 章 · 式 (6.18)–(6.20)](Chapter6Coverage.md#tracking63) |
| 数学假设 | 给定松弛行下界和实数预算。 |
| 数学结论 | 存在满足下界和平方预算的松弛量，当且仅当下界正部的平方不超过预算。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.exists_trackingSlack_iff`](../ILeanSafeAutonomyCBF/Adaptive/Tracking.lean#L156) |
| 适用限制 | 只消去一行的独立松弛变量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-050"></a>

### PACBF-050 · 消去末权重及全部自由松弛量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact pointwise feasibility criterion |
| 来源 | [第 6 章 · 式 (6.22) 的逐点程序](Chapter6Coverage.md#program63) |
| 数学假设 | 固定程序，末权重可取任意非负值，各松弛量只有下界。 |
| 数学结论 | 逐点可行等价于存在准入联合输入，使常数项非负或末权重系数严格正。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.isFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L55) |
| 适用限制 | 末权重或松弛量有上限时须重算。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-051"></a>

### PACBF-051 · 同一状态下重新设定跟踪目标

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility under retargeting |
| 来源 | [第 6 章 · 备注 6.3](Chapter6Coverage.md#remark63) |
| 数学假设 | 保持联合输入域和主行，任意替换软行与目标函数。 |
| 数学结论 | 两套程序的可行性等价。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.retarget_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L70) |
| 适用限制 | 最优输入、闭环状态和首次激活时刻可能改变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-052"></a>

### PACBF-052 · 紧子水平集上的最优决策

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Optimal decision on a compact sublevel |
| 来源 | [第 6 章 · 式 (6.22) 的逐点程序](Chapter6Coverage.md#program63) |
| 数学假设 | 有一个可行点，其可行子水平集紧，代价在该集上连续。 |
| 数学结论 | 存在全局最优可行决策。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.exists_optimal`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L76) |
| 适用限制 | 无需整片可行集有界，不保证唯一性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-053"></a>

### PACBF-053 · 加性有界误差的最坏行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Worst additive row disturbance |
| 来源 | [第 6 章 · 备注 6.3](Chapter6Coverage.md#remark63) |
| 数学假设 | 非负误差半径，主行常数项受对称区间内的加性误差影响。 |
| 数学结论 | 同一决策抵御全部误差当且仅当抵御负半径。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.robust_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L88) |
| 适用限制 | 不涵盖改变状态或其他行的未知动态。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-054"></a>

### PACBF-054 · 冻结程序与实际执行行等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Frozen program and actual PACBF inputs |
| 来源 | [第 6 章 · 式 (6.22) 的逐点程序](Chapter6Coverage.md#program63) |
| 数学假设 | 固定时刻、增广状态、输入盒与同一个决策。 |
| 数学结论 | 可行等价于实际联合输入准入、物理盒、末权重非负和全部软行成立。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.atPoint_feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L117) |
| 适用限制 | 书式展开还需验证与真实末行的关系。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-055"></a>

### PACBF-055 · 紧联合域上的硬约束见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A hard witness from compact decisions |
| 来源 | [第 6 章 · 式 (6.22) 的逐点程序](Chapter6Coverage.md#program63) |
| 数学假设 | 给定起点为 $a$ 的真实行证书，$a\le t$，状态在主链区域，联合决策集紧，当前盒包含静态物理输入集。 |
| 数学结论 | 返回硬约束见证 `Program.HardWitness`，即存在域内决策 $w$ 使偏置 $A(w)\ge0$ 或末权斜率 $B>0$。证明在零末权处取到最大值，构造了左支 $A(w)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.hardWitness`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L126) |
| 适用限制 | 缩小输入盒或无界辅助域时需另证实取。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-056"></a>

### PACBF-056 · 从增广可行过程提取逐点决策

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise projection of an augmented process |
| 来源 | [第 6 章 · 式 (6.22) 的逐点程序](Chapter6Coverage.md#program63) |
| 数学假设 | 以同一设计构建积分问题，给定可行增广过程及区间内时刻。 |
| 数学结论 | 取出该时刻、该实际状态下的可行决策。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.point_of_augmented`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L169) |
| 适用限制 | 不宣称该决策逐点最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-057"></a>

### PACBF-057 · 设计实例的冻结目标二次性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic objective for a frozen design |
| 来源 | [第 6 章 · 式 (6.22) 的逐点程序](Chapter6Coverage.md#program63) |
| 数学假设 | 物理范数代价具有二次表示。 |
| 数学结论 | 该设计的冻结目标具有二次表示。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.quadratic_cost`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveQP.lean#L177) |
| 适用限制 | 输入集可以非多面体，应另外检查线性约束表示。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-058"></a>

### PACBF-058 · 首次激活时刻的比较条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Comparison of first activation times |
| 来源 | [第 6 章 · 备注 6.3](Chapter6Coverage.md#remark63) |
| 数学假设 | 两条执行均有首次激活，第二条首次激活时第一条也激活。 |
| 数学结论 | 第一条首次激活不晚于第二条。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.FirstActive.le_of_active`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L31) |
| 适用限制 | 仅比较目标罚权大小不足以提供交叉激活事实。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-059"></a>

### PACBF-059 · 定理 6.3 的有限步递归可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite recursive feasibility for Theorem 6.3 |
| 来源 | [第 6 章 · 定理 6.3 的条件版](Chapter6Coverage.md#theorem63) |
| 数学假设 | 初态在时变集合中，各节点有硬见证，每个非终端节点最优解可取，所有最优决策可执行且全部后继留域。 |
| 数学结论 | 任意预算内的 N 次转移均有最优决策和后继，所有分支的终端节点可行。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.recursive_of_invariant`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L50) |
| 适用限制 | 不假设激活时刻有序，不推出无限时域解的存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-060"></a>

### PACBF-060 · 一个最优分支足以否定单步递归

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Failure along one optimal transition |
| 来源 | [第 6 章 · 定理 6.3 的条件版](Chapter6Coverage.md#theorem63) |
| 数学假设 | 给出当前最优决策、它的实际转移以及不可行后继。 |
| 数学结论 | 全称量化最优分支的一步递归保证不成立。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.not_recursive_one`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L70) |
| 适用限制 | 若只需某一择优规则成功，还须检查其他分支。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-061"></a>

### PACBF-061 · 半开保持区间的安全与端点可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Held PACBF safety and endpoint feasibility |
| 来源 | [第 6 章 · 定理 6.3 的条件版](Chapter6Coverage.md#theorem63) |
| 数学假设 | 保持段满足 $a<d$，真实证书、正则性、符号及初值合格，首点可行。实际保持解在 $[a,d)$ 满足联合硬行及物理盒，两者在 $[a,d]$ 内同时成立的时刻集闭。 |
| 数学结论 | 闭段上保持增广安全和输入界，末端即使更换软行和目标也可行。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.held_successor`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L115) |
| 适用限制 | 末端只给出可行决策，下一段仍须验证实际执行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-062"></a>

### PACBF-062 · 制动力下界的 Lipschitz 性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lipschitz lower force bound |
| 来源 | [第 6 章 · 第 6.2.3 节与式 (6.23)](Chapter6Coverage.md#acc-force) |
| 数学假设 | 正质量和重力常数，制动系数有全局 Lipschitz 常数。 |
| 数学结论 | 时变物理力下界有全局 Lipschitz 常数。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.ForceBounds.lower_lip`](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L44) |
| 适用限制 | 不推出下界单调。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-063"></a>

### PACBF-063 · 驱动力上界的 Lipschitz 性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lipschitz upper force bound |
| 来源 | [第 6 章 · 第 6.2.3 节与式 (6.23)](Chapter6Coverage.md#acc-force) |
| 数学假设 | 正质量和重力常数，驱动系数有全局 Lipschitz 常数。 |
| 数学结论 | 时变物理力上界有全局 Lipschitz 常数。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.ForceBounds.upper_lip`](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L53) |
| 适用限制 | 上下界的常数可不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-064"></a>

### PACBF-064 · 物理力盒成员判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Timed force membership |
| 来源 | [第 6 章 · 第 6.2.3 节与式 (6.23)](Chapter6Coverage.md#acc-force) |
| 数学假设 | 给定 ForceBounds、时刻与标量力。 |
| 数学结论 | 属于该时刻输入盒当且仅当同时满足式 (6.23) 两侧不等式。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.ForceBounds.mem_iff`](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L70) |
| 适用限制 | 变量单位是牛顿。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-065"></a>

### PACBF-065 · 时变力盒包含零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero force in every box |
| 来源 | [第 6 章 · 第 6.2.3 节与式 (6.23)](Chapter6Coverage.md#acc-force) |
| 数学假设 | 制动和驱动系数、质量、重力均正。 |
| 数学结论 | 任何时刻零力均允许。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.ForceBounds.zero_mem`](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L75) |
| 适用限制 | 未检查控制障碍约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-066"></a>

### PACBF-066 · 整段恒力可行的两处极值判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Critical times of a held force |
| 来源 | [第 6 章 · 第 6.2.3 节与式 (6.23)](Chapter6Coverage.md#acc-force) |
| 数学假设 | 非空闭时间段，使用 ForceBounds。 |
| 数学结论 | 存在两个时刻，对一切恒力，整段合法等价于通过这两个时刻分别给出的下界和上界。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.ForceBounds.exists_critical_times`](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L84) |
| 适用限制 | 两个时刻可能不同，也可能处于区间内部。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-067"></a>

### PACBF-067 · 收缩力盒的末端判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Endpoint test for shrinking force boxes |
| 来源 | [第 6 章 · 第 6.2.3 节与式 (6.23)](Chapter6Coverage.md#acc-force) |
| 数学假设 | 非空闭段内制动和驱动系数都单调不增。 |
| 数学结论 | 恒力整段合法当且仅当末时刻合法。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.ForceBounds.holds_iff_end`](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L98) |
| 适用限制 | 单调性只假设在该段上。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-068"></a>

### PACBF-068 · 按力界变化率预留裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lipschitz reserve on the force box |
| 来源 | [第 6 章 · 第 6.2.3 节与式 (6.23)](Chapter6Coverage.md#acc-force) |
| 数学假设 | 力上下界在段内有 Lipschitz 常数，起点分别留出对应常数乘时长的裕量。 |
| 数学结论 | 同一力在全闭段合法。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.ForceBounds.holds_of_margin`](../ILeanSafeAutonomyCBF/Adaptive/TimedForce.lean#L113) |
| 适用限制 | 一般只充分，单段线性收缩时可取等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-069"></a>

### PACBF-069 · 恢复过程的积分恒等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integrating factor balance |
| 来源 | [第 6 章 · 第 6.2.3 节的有限时间恢复](Chapter6Coverage.md#acc-recovery) |
| 数学假设 | 闭段上给出真实导数，导数和权重连续，终点在该段内。 |
| 数学结论 | 积分因子乘当前值等于初值加累计加权残差。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RecoveryOn.balance`](../ILeanSafeAutonomyCBF/Adaptive/Recovery.lean#L59) |
| 适用限制 | 适用于线性标量行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-070"></a>

### PACBF-070 · 有限时间恢复到非负的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Criterion for nonnegative recovery |
| 来源 | [第 6 章 · 第 6.2.3 节的有限时间恢复](Chapter6Coverage.md#acc-recovery) |
| 数学假设 | 满足恢复正则性，实际残差在闭段非负。 |
| 数学结论 | 截至给定时刻曾达到非负，当且仅当累计加权残差不小于初始缺口。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RecoveryOn.recovered_iff`](../ILeanSafeAutonomyCBF/Adaptive/Recovery.lean#L83) |
| 适用限制 | 等号可以只达到零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-071"></a>

### PACBF-071 · 有限时间恢复到严格正的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Criterion for positive recovery |
| 来源 | [第 6 章 · 第 6.2.3 节的有限时间恢复](Chapter6Coverage.md#acc-recovery) |
| 数学假设 | 满足恢复正则性，实际残差在闭段非负。 |
| 数学结论 | 截至给定时刻曾严格为正，当且仅当累计加权残差严格超过初始缺口。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RecoveryOn.positive_iff`](../ILeanSafeAutonomyCBF/Adaptive/Recovery.lean#L98) |
| 适用限制 | 每个时刻残差严格正仍可能不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-072"></a>

### PACBF-072 · 累计恢复量的线性下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower bound on cumulative recovery |
| 来源 | [第 6 章 · 第 6.2.3 节的有限时间恢复](Chapter6Coverage.md#acc-recovery) |
| 数学假设 | 权重非负且实际残差有统一严格正下界，满足恢复正则性。 |
| 数学结论 | 累计加权残差至少为已过时长乘该下界。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RecoveryOn.residual_lower`](../ILeanSafeAutonomyCBF/Adaptive/Recovery.lean#L114) |
| 适用限制 | 只在给定区间内使用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-073"></a>

### PACBF-073 · 首次过零的时限与符号

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite crossing and signs |
| 来源 | [第 6 章 · 第 6.2.3 节的有限时间恢复](Chapter6Coverage.md#acc-recovery) |
| 数学假设 | 负初值，非负权重，残差至少为正数 ε，正则区间覆盖初始缺口除以 ε 的时长。 |
| 数学结论 | 此前或届时存在唯一零点，之前严格负、之后至段末严格正。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RecoveryOn.crossing`](../ILeanSafeAutonomyCBF/Adaptive/Recovery.lean#L134) |
| 适用限制 | 过零时本身不严格正，也不保证恢复前的物理安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-074"></a>

### PACBF-074 · 扰动下一阶安全余量的等价式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Worst relative speed in the first level |
| 来源 | [第 6 章 · 第 6.2.3 节的双通道扰动](Chapter6Coverage.md#acc-robust) |
| 数学假设 | 相对速度扰动半径非负。 |
| 数学结论 | 收紧后的一级非负当且仅当对每个允许扰动真实一级均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RobustGap.level_iff`](../ILeanSafeAutonomyCBF/Adaptive/RobustGap.lean#L32) |
| 适用限制 | 采用加性速度扰动。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-075"></a>

### PACBF-075 · 双扰动下共同决策的等价式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common decision for two disturbances |
| 来源 | [第 6 章 · 第 6.2.3 节的双通道扰动](Chapter6Coverage.md#acc-robust) |
| 数学假设 | 两扰动半径及第一罚权非负，固定同一组决策。 |
| 数学结论 | 收紧行非负当且仅当所有允许扰动下收紧一级的导数行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RobustGap.row_iff`](../ILeanSafeAutonomyCBF/Adaptive/RobustGap.lean#L41) |
| 适用限制 | 扰动集是两个闭区间的直积。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-076"></a>

### PACBF-076 · 鲁棒行的精确裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact reserve of the robust row |
| 来源 | [第 6 章 · 第 6.2.3 节的双通道扰动](Chapter6Coverage.md#acc-robust) |
| 数学假设 | 给定间距、相对速度、两通道半径和决策。 |
| 数学结论 | 收紧行等于名义行减去加速度半径与两权重之和乘速度半径的总和。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RobustGap.row_eq`](../ILeanSafeAutonomyCBF/Adaptive/RobustGap.lean#L56) |
| 适用限制 | 代数恒等式本身不提供安全保证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-077"></a>

### PACBF-077 · 双扰动下闭段安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety under two bounded disturbances |
| 来源 | [第 6 章 · 第 6.2.3 节的双通道扰动](Chapter6Coverage.md#acc-robust) |
| 数学假设 | 间距、罚权、收紧一级初值非负，实际导数匹配，噪声有界，辅助行和收紧行逐时成立，末权非负。 |
| 数学结论 | 闭段内间距、罚权、收紧一级和实际一级均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RobustGap.safe_on`](../ILeanSafeAutonomyCBF/Adaptive/RobustGap.lean#L64) |
| 适用限制 | 要求给定解，未对噪声求导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-078"></a>

### PACBF-078 · 冻结鲁棒程序的决策判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust frozen decision test |
| 来源 | [第 6 章 · 第 6.2.3 节的双通道扰动](Chapter6Coverage.md#acc-robust) |
| 数学假设 | 给定冻结参数、力盒、加速度映射、软行、目标及完整决策。 |
| 数学结论 | 可行当且仅当输入、辅助行、末权、收紧行及每个松弛条件同时满足。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RobustGap.feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/DisturbedHold.lean#L36) |
| 适用限制 | 不讨论最小值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-079"></a>

### PACBF-079 · 冻结鲁棒程序非空的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of the robust program |
| 来源 | [第 6 章 · 第 6.2.3 节的双通道扰动](Chapter6Coverage.md#acc-robust) |
| 数学假设 | 加速度随力单调不减，辅助输入和末权无额外上界，软松弛自由。 |
| 数学结论 | 力盒非空，且间距正、收紧一级正、下端制动配最小辅助输入与零末权通过收紧行三者至少一项成立，恰好刻画可行性。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RobustGap.isFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/DisturbedHold.lean#L45) |
| 适用限制 | 仅为给定状态与时刻的存在判据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-080"></a>

### PACBF-080 · 时变状态集内的鲁棒递归可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Policy recursion in a time-dependent tube |
| 来源 | [第 6 章 · 第 6.2.3 节的采样策略](Chapter6Coverage.md#acc-policy) |
| 数学假设 | 策略在每个集合内可行，对每种扰动有解，每个解从当前点出发、全段合格并到达下一集合。 |
| 数学结论 | 任意给定有限步内该策略可继续执行且终端可行。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.robustRun_of_tube`](../ILeanSafeAutonomyCBF/Synthesis/DisturbedHold.lean#L103) |
| 适用限制 | 不量化所有最优策略。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-081"></a>

### PACBF-081 · 给定扰动序列的实际路径提取

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Path extraction for a disturbance sequence |
| 来源 | [第 6 章 · 第 6.2.3 节的采样策略](Chapter6Coverage.md#acc-policy) |
| 数学假设 | 给定策略满足 RobustRun，并指定扰动序列。 |
| 数学结论 | 存在节点和分段解，首尾拼接、逐段执行和验证，末节点程序可行。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.RobustRun.paths`](../ILeanSafeAutonomyCBF/Synthesis/DisturbedHold.lean#L119) |
| 适用限制 | 只对指定有限前缀作结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-082"></a>

### PACBF-082 · 固定增益证书在双链合格域上的限制

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction of a fixed-gain certificate to the joint safe region |
| 来源 | [第 6 章 · 定义 6.1 的受限域与沿解安全](Chapter6Coverage.md#pacbf-safe-domain) |
| 数学假设 | 给定固定增益的完整证书，包括相对阶、辅助 HOCBF、增益及光滑性，以及式 (6.7) 主链交集上的逐点上确界条件。 |
| 数学结论 | 保留同一组见证，在同时满足全部辅助低层条件的状态上得到受限证书。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFWith.onSafe`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L150) |
| 适用限制 | 只改变上确界的状态域，未改变决策集合或末权的全称量词。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-083"></a>

### PACBF-083 · 受限证书扩展到主链交集的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact extension criterion outside the auxiliary region |
| 来源 | [第 6 章 · 定义 6.1 的受限域与沿解安全](Chapter6Coverage.md#pacbf-safe-domain) |
| 数学假设 | 给定双链合格域上的固定增益证书。 |
| 数学结论 | 同一增益与末行在主链交集上满足完整证书，当且仅当对每个允许时刻、每个主链合格但辅助低层不全合格的状态、每个非负末权，原决策域上的上确界非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFOnSafeWith.full_iff`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L156) |
| 适用限制 | 不允许更换增益。缺失域为空时补充条件自动成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-084"></a>

### PACBF-084 · 沿解执行行下界与双链安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint safety from executed lower bounds along a solution |
| 来源 | [第 6 章 · 定义 6.1 的受限域与沿解安全](Chapter6Coverage.md#pacbf-safe-domain) |
| 数学假设 | 正阶、低层正则、辅助 HOCBF 证书及负侧符号成立。给定联合闭段解、双链合格初值、非负末权，同一决策逐时合法且执行行处于零与真实末行之间。 |
| 数学结论 | 闭段上主链及全部辅助低层保持非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Regular.safe_on_of_le`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L289) |
| 适用限制 | 无需主链上确界条件。执行条件覆盖整条给定解，不能先假设全段已安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-085"></a>

### PACBF-085 · 受限域 PACBF 的闭段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Interval safety under the restricted PACBF certificate |
| 来源 | [第 6 章 · 定义 6.1 的受限域与沿解安全](Chapter6Coverage.md#pacbf-safe-domain) |
| 数学假设 | 真实末行的受限域证书、低层正则和负侧符号成立。给定真实联合解、合格初值及逐时合法的实际控制对和非负末权。 |
| 数学结论 | 给定闭段内每个时刻的联合状态均属于对应的双链安全集。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFOnSafeWith.mem_on`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L393) |
| 适用限制 | 不从受限域证书推出控制选取、解存在或原定义的宽域证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-086"></a>

### PACBF-086 · 受限域 PACBF 的前向不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance under the restricted PACBF certificate |
| 来源 | [第 6 章 · 定义 6.1 的受限域与沿解安全](Chapter6Coverage.md#pacbf-safe-domain) |
| 数学假设 | 真实末行的受限证书、低层正则、负侧符号和非负末权成立。从合格初值出发的每条全时解上实际控制均逐时满足联合约束。 |
| 数学结论 | 联合系统从给定时刻起保持双链时变安全集。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFOnSafeWith.forwardInvariant`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L402) |
| 适用限制 | 结论量化给定全时解，不保证从每个初态都存在全时解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-087"></a>

### PACBF-087 · 受限域证书下的物理解与罚权投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical solution and penalty outputs under a restricted certificate |
| 来源 | [第 6 章 · 定义 6.1 的受限域与沿解安全](Chapter6Coverage.md#pacbf-safe-domain) |
| 数学假设 | 与受限域闭段安全定理相同，使用联合系统的实际控制及辅助历史。 |
| 数学结论 | 第一分量是对应物理反馈的闭段解，物理障碍与各动态罚权在段内均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFOnSafeWith.project_on`](../ILeanSafeAutonomyCBF/Adaptive/PACBF.lean#L412) |
| 适用限制 | 投影保留给定辅助历史，不能只凭物理初值决定辅助初值或推断最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-088"></a>

### PACBF-088 · 首次采样激活的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First activation on a sampling grid |
| 来源 | [第 6 章 · 定理 6.3 的激活的两种含义](Chapter6Coverage.md#sampled-activation) |
| 数学假设 | 给定自然数编号的激活事件及候选序号。 |
| 数学结论 | 该序号为首次采样激活，当且仅当该处激活且此前各序号均未激活。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.firstSampleActive_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L136) |
| 适用限制 | 序号只在采样网格上比较，未检查中间时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-089"></a>

### PACBF-089 · 从采样序号返回实际时刻

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Real time of the first sampled event |
| 来源 | [第 6 章 · 定理 6.3 的激活的两种含义](Chapter6Coverage.md#sampled-activation) |
| 数学假设 | 采样时钟单调不减、初始时刻非负，且已知首次激活序号。 |
| 数学结论 | 该序号的时刻是限制在采样网格上的首次激活时间。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.FirstSampleActive.firstActive`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L143) |
| 适用限制 | 若连续时间还可在网格外激活，首次时刻可能更早。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-090"></a>

### PACBF-090 · 上确界激活与执行行激活的等价判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact test for supremum activation |
| 来源 | [第 6 章 · 定理 6.3 的激活的两种含义](Chapter6Coverage.md#sampled-activation) |
| 数学假设 | 原上确界决策域覆盖冻结程序的硬决策域，末罚权和实际决策固定。 |
| 数学结论 | 上确界激活当且仅当执行行激活且所有候选主行均非正。两种激活均要求实际决策可行并使每条辅助行取等。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.supActive_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L164) |
| 适用限制 | 不能把竞争输入限于当前优化器，也不能改变末罚权。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-091"></a>

### PACBF-091 · 上确界激活推出执行行激活

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Supremum activation implies executed equality |
| 来源 | [第 6 章 · 定理 6.3 的激活的两种含义](Chapter6Coverage.md#sampled-activation) |
| 数学假设 | 上确界激活成立且决策域包含当前硬决策域。 |
| 数学结论 | 给定的可行决策使主行和所有辅助行同时取等。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.SupActive.active`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L182) |
| 适用限制 | 单独的上确界为零不保证有可行决策或所有辅助行取等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-092"></a>

### PACBF-092 · 式 (6.12) 与冻结程序激活的衔接

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Printed and frozen activation at one state |
| 来源 | [第 6 章 · 定理 6.3 的激活的两种含义](Chapter6Coverage.md#sampled-activation) |
| 数学假设 | 给定实际程序、可行域与辅助行。对于固定状态和末权，原书展开行与真实行对所有控制对相等。 |
| 数学结论 | 以原联合决策域检验的上确界激活等价于实际行激活且式 (6.12) 的上确界为零。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.supActive_atPoint_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L241) |
| 适用限制 | 冻结程序仍叠加当前输入盒。辅助行由调用者提供。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-093"></a>

### PACBF-093 · 一步递归可行的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One-step recursive feasibility by hard witnesses |
| 来源 | [第 6 章 · 定理 6.3 的有限步可行的补充条件](Chapter6Coverage.md#sampled-recursion) |
| 数学假设 | 固定程序族、实际转移关系、当前节点。 |
| 数学结论 | 一步递归可行当且仅当当前有最优解，每个最优解都有实际后继，且每个后继存在下一程序的硬约束见证。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.recursive_one_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L190) |
| 适用限制 | 后继允许重选末权与软松弛。一步不保证更长时域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-094"></a>

### PACBF-094 · 有限步递归可行与时变集合族的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite recursion and invariant families |
| 来源 | [第 6 章 · 定理 6.3 的有限步可行的补充条件](Chapter6Coverage.md#sampled-recursion) |
| 数学假设 | 固定有限步数、初始序号、状态及全部最优后继的转移关系。 |
| 数学结论 | 递归可行当且仅当存在包含起点的时变集合族，逐点满足硬约束见证、非终点最优解存在、每个最优解有运行及所有后继留在下一集合。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.recursive_iff_exists_invariant`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L207) |
| 适用限制 | 集合族可依赖终点。反向构造不承诺给出易计算的集合或无限时域结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-095"></a>

### PACBF-095 · 无主行上确界假设的保持段安全与后继可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Held safety and next feasibility from execution |
| 来源 | [第 6 章 · 定理 6.3 的有限步可行的补充条件](Chapter6Coverage.md#sampled-recursion) |
| 数学假设 | 正阶、辅助证书、正则与符号、合格初值、当前可行选择和正时长真实保持解。半开段执行全部硬行和输入盒，闭段内的通过时刻集合闭。 |
| 数学结论 | 整个闭段安全且物理输入合法。沿用硬决策与末权，更新软松弛后，下一冻结程序可行。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Regular.safe_hold`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L83) |
| 适用限制 | 输入盒及硬行按给定时变数据延续。没有推出解存在或最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-096"></a>

### PACBF-096 · 由实际保持段执行推出多步递归可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive feasibility from actual holds |
| 来源 | [第 6 章 · 定理 6.3 的有限步可行的补充条件](Chapter6Coverage.md#sampled-recursion) |
| 数学假设 | 严格递增时钟，给定安全且当前可行的初值。正则、符号和各段辅助证书成立，安全可行节点存在最优解，每个最优解都有保持解，所有保持解满足半开段实际硬约束和通过时刻闭性。 |
| 数学结论 | 有限时域内，真实保持转移下的每个最优分支都可继续且终端程序可行。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.recursive_of_holds`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveFeasibility.lean#L274) |
| 适用限制 | 须检查所有最优决策的所有真实保持解，单个采样点取等不能替代。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-097"></a>

### PACBF-097 · 保持裕量与原程序可行性的等价条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility with a nonnegative reserve |
| 来源 | [第 6 章 · 第 6.2.3 节的保持裕量](Chapter6Coverage.md#hold-margin) |
| 数学假设 | 给定冻结程序、非负裕量和完整决策。 |
| 数学结论 | 仅将主行截距减去裕量后，该决策可行当且仅当原程序可行且原主行残差不小于裕量。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.feasible_reserve_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveHoldMargin.lean#L31) |
| 适用限制 | 结论逐个决策成立，尚未比较最优解或保持段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-098"></a>

### PACBF-098 · 动态罚权下保持段主行的精确增量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact row increment under a held auxiliary rate |
| 来源 | [第 6 章 · 第 6.2.3 节的保持裕量](Chapter6Coverage.md#hold-margin) |
| 数学假设 | 物理输入、辅助速率与末权保持，第一罚权按初值加速率乘局部时间演化。 |
| 数学结论 | 主行增量等于负加速度增量、相对速度与间距的加权增量及罚权变化项之和。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RobustGap.row_increment`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveHoldMargin.lean#L48) |
| 适用限制 | 等式是代数恒等式，须另证物理轨迹与输入合法性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-099"></a>

### PACBF-099 · 由单侧变化界估计保持段主行残差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower bound on the row from one-sided rates |
| 来源 | [第 6 章 · 第 6.2.3 节的保持裕量](Chapter6Coverage.md#hold-margin) |
| 数学假设 | 初始罚权、辅助速率、末权与局部时间非负。给定加速度增幅上界、相对速度与间距降幅上界及罚权变化项的系数下界。 |
| 数学结论 | 当前残差至少为初值减去显式损失率与局部时间之积。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RobustGap.row_lower_of_rates`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveHoldMargin.lean#L60) |
| 适用限制 | 仅在满足各界的时刻成立，未包括负辅助速率。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-100"></a>

### PACBF-100 · 采样裕量保证闭保持段的主行非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A sufficient budget for the full closed hold |
| 来源 | [第 6 章 · 第 6.2.3 节的保持裕量](Chapter6Coverage.md#hold-margin) |
| 数学假设 | 非负罚权、辅助速率和末权。各单侧界覆盖整段，初始行值至少为损失率正部乘段长。 |
| 数学结论 | 保持段内包括终点的每个时刻，鲁棒主行均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RobustGap.row_on_of_reserve`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveHoldMargin.lean#L74) |
| 适用限制 | 预算是充分条件，未断言它是最小裕量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-101"></a>

### PACBF-101 · 由保持裕量推出双通道扰动下的安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust gap safety from a holding reserve |
| 来源 | [第 6 章 · 第 6.2.3 节的保持裕量](Chapter6Coverage.md#hold-margin) |
| 数学假设 | 满足整段裕量判据及非负初始间距与一级下界。间距与相对速度满足受扰导数关系，扰动逐时有界。 |
| 数学结论 | 闭段内净间距、第一罚权、收紧一级和实际一级均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.RobustGap.safe_on_of_reserve`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveHoldMargin.lean#L88) |
| 适用限制 | 对给定解成立。解存在、物理输入界及跨段延续须另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-102"></a>

### PACBF-102 · 合成物理与辅助过程的联合解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint solution of the physical and auxiliary processes |
| 来源 | [第 6 章 · 式 (6.16)–(6.22) 的过程投影](Chapter6Coverage.md#pacbf-process) |
| 数学假设 | 给定同一时域上的增广可行过程，两路解按实际决策信号执行。 |
| 数学结论 | 将输入对视为只读时间的反馈，增广状态满足联合系统的闭区间解方程。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.TimedProblem.AugmentedFeasible.joint_solution`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveProcess.lean#L24) |
| 适用限制 | 允许一般硬约束谓词。该步只合成已有解，不产生安全性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-103"></a>

### PACBF-103 · 从增广可行过程提取实际联合输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Executed inputs of a feasible PACBF process |
| 来源 | [第 6 章 · 式 (6.16)–(6.22) 的过程投影](Chapter6Coverage.md#pacbf-process) |
| 数学假设 | 过程满足同一设计的 `Design.horizon`，包括实际两路动力学和逐时冻结约束。 |
| 数学结论 | 每个时刻的实际输入对满足全部辅助约束与当时末权下的真实主行。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.inputs_of_augmented`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveProcess.lean#L45) |
| 适用限制 | 使用实际决策，不能用各时刻另有可行输入代替。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-104"></a>

### PACBF-104 · 增广可行过程的双链安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety of both chains along a feasible PACBF process |
| 来源 | [第 6 章 · 式 (6.16)–(6.22) 的过程投影](Chapter6Coverage.md#pacbf-process) |
| 数学假设 | 辅助 HOCBF 证书齐全，递推满足 `Regular` 与 `Signs`，主辅完整初值合格，给定同一设计的增广可行过程。 |
| 数学结论 | 在整个闭时域内保持主链与所有辅助链的安全集合。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.safe_of_augmented`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveProcess.lean#L55) |
| 适用限制 | 已知真实执行，故无需额外检验主行上确界。未断言过程存在或可延拓。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-105"></a>

### PACBF-105 · 增广可行过程的物理安全投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical safety projection of a feasible PACBF process |
| 来源 | [第 6 章 · 式 (6.16)–(6.22) 的过程投影](Chapter6Coverage.md#pacbf-process) |
| 数学假设 | 同一设计具有受限域真实行证书，满足 `Regular`、`Signs` 及主辅完整初值，给定增广可行过程。 |
| 数学结论 | 同一物理状态与控制在原问题中满足初值、动力学、静态与时变输入界和全段安全。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.original_of_augmented`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveProcess.lean#L70) |
| 适用限制 | 只推出 `OriginalFeasible`。目标可积性与最优性另验，缺失主链初值见[反例 133](Assumptions.md#pacbf-133)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-106"></a>

### PACBF-106 · 由指定初态的存在见证得到 PACBF 全时安全解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A safe PACBF solution from a given start |
| 来源 | [第 6 章 · 定理 6.1 与 6.4 的全时解存在性](Chapter6Coverage.md#adaptive-existence) |
| 数学假设 | 定理 6.1 的受限域真实行证书、正则性、符号、非负末权和完整初值齐全。所有合格起点的全时解均执行实际行，且指定初态有全时解。 |
| 数学结论 | 存在保留给定起点的全时联合解，所有主辅层保持合格且物理输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFOnSafeWith.exists_safe`](../ILeanSafeAutonomyCBF/Adaptive/Existence.lean#L35) |
| 适用限制 | 存在见证须对应相同闭环、时刻与初态。可由全域证书经 `onSafe` 调用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-107"></a>

### PACBF-107 · 一致状态 Lipschitz 条件下的 PACBF 全时安全解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | PACBF global safety under a uniform state Lipschitz bound |
| 来源 | [第 6 章 · 定理 6.1 与 6.4 的全时解存在性](Chapter6Coverage.md#adaptive-existence) |
| 数学假设 | 两状态空间完备，联合闭环对状态一致全局 Lipschitz、对时间连续。满足受限域证书、正则性、符号、非负末权、逐状态实际执行和完整初值。 |
| 数学结论 | 构造从该初态出发的全时联合解并证明全程联合安全、物理输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.IsPACBFOnSafeWith.exists_safe_of_lipschitz`](../ILeanSafeAutonomyCBF/Adaptive/Existence.lean#L48) |
| 适用限制 | 逐状态执行是充分条件。仅沿解执行或缺少一致常数时可使用 [PACBF-106](#pacbf-106)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-108"></a>

### PACBF-108 · 递归可行的最优后继判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive feasibility via all optimal successors |
| 来源 | [第 6 章 · 备注 6.3 的目标调整与递归可行性](Chapter6Coverage.md#pacbf-retarget) |
| 数学假设 | 指定采样程序、转移关系、起点与剩余步数。 |
| 数学结论 | 递归可行 $N+1$ 步当且仅当最优解存在、每个最优解都可执行且所有最优后继均可继续 $N$ 步。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.recursive_succ_iff_next`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveRetarget.lean#L42) |
| 适用限制 | 后继集为空时，集合包含自动成立，仍须验证最优解实取与可执行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-109"></a>

### PACBF-109 · 在共同可延续域上调整目标

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Retargeting on a common continuation domain |
| 来源 | [第 6 章 · 备注 6.3 的目标调整与递归可行性](Chapter6Coverage.md#pacbf-retarget) |
| 数学假设 | 参考程序的逐时状态集可保持，终端可行性可迁移。新程序在域内每个非终端节点取得最优值，每个最优解可执行且所有后继均留在下一域。 |
| 数学结论 | 同一状态集族对新程序也满足有限时域保持条件。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.InvariantThrough.retarget`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveRetarget.lean#L56) |
| 适用限制 | 无需两个目标的最优后继相同。该结论只涉及采样节点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-110"></a>

### PACBF-110 · 由最优后继包含迁移递归可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of recursive feasibility by optimal successor inclusion |
| 来源 | [第 6 章 · 备注 6.3 的目标调整与递归可行性](Chapter6Coverage.md#pacbf-retarget) |
| 数学假设 | 同一转移关系下，参考目标递归可行，终端可行性与可执行性可迁移。在参考程序可推进的各状态，新目标的所有最优后继均落入参考目标的最优后继集。 |
| 数学结论 | 新目标从同一状态出发具有相同步数的递归可行性。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.Recursive.of_next_subset`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveRetarget.lean#L72) |
| 适用限制 | 包含方向从新目标指向参考目标。这是充分条件，[下游正例](LibraryUsage.md#pacbf-retarget)说明其非必要性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-111"></a>

### PACBF-111 · 可行性唯一确定实际输入时的目标迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Retargeting when feasibility forces the applied input |
| 来源 | [第 6 章 · 备注 6.3 的目标调整与递归可行性](Chapter6Coverage.md#pacbf-retarget) |
| 数学假设 | 仅更换软行和代价。在参考程序可推进处，所有可行决策具有相同联合输入，新目标最优解实取，转移仅依赖实际输入、节点和状态。 |
| 数学结论 | 参考程序的递归可行性传递给新程序，无需固定末罚权或松弛变量。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.Recursive.retarget_of_forced`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveRetarget.lean#L87) |
| 适用限制 | 要求全部影响状态的输入被唯一确定。只知某个最优输入饱和不够，见[反例 135](Assumptions.md#pacbf-135)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-112"></a>

### PACBF-112 · 任意目标切换与共同可延续域的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Arbitrary target switching iff a common invariant family exists |
| 来源 | [第 6 章 · 备注 6.3 的目标调整与递归可行性](Chapter6Coverage.md#pacbf-retarget) |
| 数学假设 | 两个程序使用相同的状态、决策类型与实际转移关系。指定初态、起始节点及有限步数。 |
| 数学结论 | 每个节点均可任选目标且所有分支递归可行，当且仅当存在包含初态的共同逐时保持域。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.switching_iff_exists_common`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveRetarget.lean#L111) |
| 适用限制 | 终端要求两程序均可行。共同域可随时域改变，无需终端最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-113"></a>

### PACBF-113 · 任意切换保证两个固定目标分别递归可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive feasibility of both fixed targets under switching |
| 来源 | [第 6 章 · 备注 6.3 的目标调整与递归可行性](Chapter6Coverage.md#pacbf-retarget) |
| 数学假设 | 在指定有限步内允许逐节点任意选择两种目标，所有最优分支及后继都可继续。 |
| 数学结论 | 各自保持一个固定目标均递归可行。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.Switching.recursive_both`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveRetarget.lean#L160) |
| 适用限制 | 两条固定目标轨迹未覆盖混合切换序列，逆向推断需要另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-114"></a>

### PACBF-114 · 由增广过程得到逐通道跟踪微分不等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Tracking inequality for each executed PACBF channel |
| 来源 | [第 6 章 · 跟踪误差与内部状态收敛](Chapter6Coverage.md#tracking-convergence) |
| 数学假设 | 在正时长闭区间上有增广可行过程，选定通道的误差平方在所访问的辅助状态处可微。 |
| 数学结论 | 该平方沿实际解有区间内导数，导数加衰减率乘该平方不超过同一决策的该通道松弛量。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.tracking_of_augmented`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveTracking.lean#L34) |
| 适用限制 | 在端点取区间内导数。未要求误差本身可微，也未断言有限时域可行即可渐近跟踪。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-115"></a>

### PACBF-115 · 沿全时解由消失松弛推出跟踪误差趋零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Tracking error decay with vanishing slack along a ray |
| 来源 | [第 6 章 · 跟踪误差与内部状态收敛](Chapter6Coverage.md#tracking-convergence) |
| 数学假设 | 任意维输入的实际辅助解存在于整个时间射线。误差平方在每个访问点可微，正衰减率的软行逐时执行，松弛量趋零。 |
| 数学结论 | 标量误差趋于零。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.trackingError_tendsto_of_row`](../ILeanSafeAutonomyCBF/Adaptive/TrackingConvergence.lean#L31) |
| 适用限制 | 不保证全时解存在、控制可行或内部状态收敛。两类自适应跟踪均可用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-116"></a>

### PACBF-116 · 四阶辅助块的三因子跟踪误差展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Moving error of a fourth-order block with factored gains |
| 来源 | [第 6 章 · 跟踪误差与内部状态收敛](Chapter6Coverage.md#tracking-convergence) |
| 数学假设 | 四个坐标按积分链顺序排列，使用 `fourthGains a b c` 与常数目标。 |
| 数学结论 | 误差为 $π_3+(a+b+c)π_2+(ab+ac+bc)π_1+abc(π_0-p^*)$。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.trackingError_fourth`](../ILeanSafeAutonomyCBF/Adaptive/TrackingConvergence.lean#L50) |
| 适用限制 | 这是代数恒等式，无需速率为正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-117"></a>

### PACBF-117 · 由末坐标误差衰减推出四个坐标收敛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convergence of all four coordinates from a decaying moving error |
| 来源 | [第 6 章 · 跟踪误差与内部状态收敛](Chapter6Coverage.md#tracking-convergence) |
| 数学假设 | 三个因子速率均严格为正。沿同一全时轨迹，前三个坐标的导数等于各自后继，按三因子构造的误差趋零。 |
| 数学结论 | 首坐标趋于目标，其余三个坐标均趋零。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.fourth_tendsto_of_error`](../ILeanSafeAutonomyCBF/Adaptive/TrackingConvergence.lean#L61) |
| 适用限制 | 只涉及指定的四个坐标。三个实负根是一组充分条件，不能只检查系数正性，见[反例 136](Assumptions.md#pacbf-136)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-118"></a>

### PACBF-118 · 由正规形的实际软行推出四个坐标收敛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Four-coordinate convergence from an executed normal-form row |
| 来源 | [第 6 章 · 跟踪误差与内部状态收敛](Chapter6Coverage.md#tracking-convergence) |
| 数学假设 | 全时实际解沿途满足四阶标量正规形，三因子速率与衰减率均严格为正。软行用实际输入执行且松弛量趋零。 |
| 数学结论 | 末坐标跟踪误差的衰减和链式导数条件均可导出，四个坐标分别趋于目标、零、零、零。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.fourth_tendsto_of_row`](../ILeanSafeAutonomyCBF/Adaptive/TrackingConvergence.lean#L104) |
| 适用限制 | 仅在描述的辅助块上成立。硬约束、最优性和其他未观测状态需要分别验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-119"></a>

### PACBF-119 · 归一化罚函数在决策空间上的连续性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of the normalized objective |
| 来源 | [第 6 章 · 辅助输入方向与最小值实取](Chapter6Coverage.md#pacbf-attainment) |
| 数学假设 | 物理努力函数在非负实轴上连续。 |
| 数学结论 | 固定参数后，式 (6.22) 的被积函数对联合决策连续。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Objective.continuous_normalized`](../ILeanSafeAutonomyCBF/Adaptive/ObjectiveSublevel.lean#L27) |
| 适用限制 | 该结论只核对连续性。尺度的正性另由 `Objective.Valid` 检查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-120"></a>

### PACBF-120 · 限制末权范围时的归一化代价紧子水平集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compact sublevels under a compact terminal range |
| 来源 | [第 6 章 · 辅助输入方向与最小值实取](Chapter6Coverage.md#pacbf-attainment) |
| 数学假设 | 归一化参数有效，努力函数在非负实轴上连续。物理输入及末权分别属于指定紧集，每个辅助输入有固定下界。 |
| 数学结论 | 任意有限代价上界下，满足这些限制的决策集紧。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Objective.Valid.isCompact_sublevel_of_mem`](../ILeanSafeAutonomyCBF/Adaptive/ObjectiveSublevel.lean#L84) |
| 适用限制 | 允许 $Q=0$。此处尚未加入主行和辅助行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-121"></a>

### PACBF-121 · 正末项权重下的归一化代价紧子水平集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compact sublevels with positive terminal penalty |
| 来源 | [第 6 章 · 辅助输入方向与最小值实取](Chapter6Coverage.md#pacbf-attainment) |
| 数学假设 | 归一化参数有效，$Q>0$，努力函数在非负实轴上连续，物理输入在紧集内，每个辅助输入都有下界。 |
| 数学结论 | 任意有限代价上界下，对应的决策集紧。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Objective.Valid.isCompact_sublevel`](../ILeanSafeAutonomyCBF/Adaptive/ObjectiveSublevel.lean#L107) |
| 适用限制 | 下界可以为负。归一化尺度本身不限制命令范围。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-122"></a>

### PACBF-122 · 可行代价无下界排除最优决策

| 属性 | 内容 |
| --- | --- |
| 英文名称 | An unbounded feasible cost image rules out a minimizer |
| 来源 | [第 6 章 · 辅助输入方向与最小值实取](Chapter6Coverage.md#pacbf-attainment) |
| 数学假设 | 冻结程序可行集的代价像没有实数下界。 |
| 数学结论 | 不存在满足该程序最优性定义的决策。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.no_optimal_of_not_bddBelow`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveAttainment.lean#L27) |
| 适用限制 | 最优解不存在也可能源于有限下确界未取到。见[反例 138](Assumptions.md#pacbf-138)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-123"></a>

### PACBF-123 · 固定控制与松弛时的最小可行末权

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Least feasible terminal gain at fixed commands and slacks |
| 来源 | [第 6 章 · 辅助输入方向与最小值实取](Chapter6Coverage.md#pacbf-attainment) |
| 数学假设 | 给定一个可行决策，主行写成 $A(w)+rB\ge0$。 |
| 数学结论 | 固定联合控制与松弛后，最小可行末权在 $B>0$ 时为 $\max(0,-A(w)/B)$，其余情形为零。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.isLeast_terminal`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveAttainment.lean#L41) |
| 适用限制 | 该选择只保证末权最小。正末项权重下它可能改变代价。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-124"></a>

### PACBF-124 · PACBF 冻结程序的可行集闭性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed feasible set of a frozen PACBF program |
| 来源 | [第 6 章 · 辅助输入方向与最小值实取](Chapter6Coverage.md#pacbf-attainment) |
| 数学假设 | 固定时间与联合状态，使用 `Design.point` 的实际约束。 |
| 数学结论 | 全部物理、辅助、主行、末权与软行约束的共同可行集闭。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.isClosed_feasible`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveAttainment.lean#L80) |
| 适用限制 | 不保证集合非空或有界，也不要求误差对状态可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-125"></a>

### PACBF-125 · 由辅助输入下界推出可行子水平集紧性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compact feasible sublevels from auxiliary lower bounds |
| 来源 | [第 6 章 · 辅助输入方向与最小值实取](Chapter6Coverage.md#pacbf-attainment) |
| 数学假设 | 归一化参数有效，努力函数在非负实轴上连续，物理输入与当前盒的交集紧，各辅助输入在可行集上有下界，$Q>0$。 |
| 数学结论 | 任意有限代价上界对应的冻结可行子水平集紧。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.isCompact_sublevel_of_lower`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveAttainment.lean#L99) |
| 适用限制 | 不要求给辅助控制添加人为上界。$Q=0$ 时另用最小末权截面。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-126"></a>

### PACBF-126 · 零末项权重时的最小末权紧截面

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compact least-gain section at zero terminal penalty |
| 来源 | [第 6 章 · 辅助输入方向与最小值实取](Chapter6Coverage.md#pacbf-attainment) |
| 数学假设 | 归一化参数有效，$Q=0$，努力函数在非负实轴上连续，物理域紧，各辅助输入在可行集上有下界。 |
| 数学结论 | 将任意可行子水平集限制到最小可行末权后，所得集合紧。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.isCompact_least_sublevel`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveAttainment.lean#L126) |
| 适用限制 | [独立下游正例](LibraryUsage.md#pacbf-attainment)表明即使最优值能取到，原问题的可行子水平集仍可不紧。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-127"></a>

### PACBF-127 · 辅助输入有下界时冻结最优解存在

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment under lower bounds on the auxiliary commands |
| 来源 | [第 6 章 · 辅助输入方向与最小值实取](Chapter6Coverage.md#pacbf-attainment) |
| 数学假设 | 冻结问题可行，归一化参数有效，努力函数在非负实轴上连续，物理域紧，各辅助输入在可行集上有下界。 |
| 数学结论 | 式 (6.22) 对应的冻结代价在原可行集上达到最小值，涵盖 $Q>0$ 和 $Q=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Design.exists_optimal_of_lower`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveAttainment.lean#L152) |
| 适用限制 | 不保证唯一性、沿时间的最优选择或时域积分最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-128"></a>

### PACBF-128 · 固定硬指令的逐点可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise feasibility with fixed hard data |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 固定联合输入及末级罚权，允许自由重选各软行的松弛量。 |
| 数学结论 | 存在可行松弛当且仅当联合输入属于当前域、末级罚权非负且主行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.heldFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveConsistency.lean#L32) |
| 适用限制 | 适用于 `Program` 的无上界松弛，不含硬行放宽。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-129"></a>

### PACBF-129 · 一致重建下的可行性传递

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility transfer under consistent reconstruction |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 实际与重建决策的联合输入、末级罚权分别相等，重建决策可行。 |
| 数学结论 | 实际硬指令可用重建松弛满足当前程序。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.SameHard.heldFeasible`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveConsistency.lean#L42) |
| 适用限制 | 物理输入一致不足以推出联合输入一致。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-130"></a>

### PACBF-130 · 执行守卫的硬指令保证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Held feasibility from a checked guard |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 在实际时刻和状态上通过 `Checked`，含原守卫、一致性与重建可行。 |
| 数学结论 | 在该点，实际硬指令可行。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.Checked.heldFeasible`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveConsistency.lean#L65) |
| 适用限制 | 单点检查不覆盖整段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-131"></a>

### PACBF-131 · 同一执行下的守卫传递

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Guard transfer on unchanged executions |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 给定有限步鲁棒策略执行，策略的每条解上原守卫逐时推出目标守卫。 |
| 数学结论 | 保持策略、扰动、轨迹、步长及终端条件，得到目标守卫下的鲁棒执行。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.RobustRun.strengthen`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveConsistency.lean#L71) |
| 适用限制 | 须对同一策略的每条解证明蕴含，不能只测试选出的解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-132"></a>

### PACBF-132 · 一致策略增加检查前后的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Checked runs of a consistent policy |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 在策略的所有执行段，原守卫逐时蕴含硬指令一致及重建可行。 |
| 数学结论 | 加上 `Checked` 前后的有限步鲁棒执行等价。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.robustRun_checked_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveConsistency.lean#L85) |
| 适用限制 | 见[反例 141](Assumptions.md#pacbf-141)。一致性须针对实际策略。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="pacbf-133"></a>

### PACBF-133 · 鲁棒执行中的实际硬指令可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Held feasibility throughout robust execution |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 给定 `Checked` 下的有限步鲁棒执行。 |
| 数学结论 | 每个允许扰动下存在解，每条解在整段满足原守卫及实际硬指令可行性，后继延续至终端。 |
| Lean 声明 | [`SafeAutonomyCBF.PACBF.Program.RobustRun.heldFeasible`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveConsistency.lean#L97) |
| 适用限制 | 允许代数松弛变化。无最优性断言，也未自动验证辅助动力学。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 松弛自适应控制障碍函数 RACBF

<a id="racbf-001"></a>

### RACBF-001 · 同一控制对的两条执行约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A common pair for both control rows |
| 来源 | [第 6 章 · 定义 6.2 与式 (6.24)–(6.30)](Chapter6Coverage.md#racbf-definition) |
| 数学假设 | 给定时刻、增广状态及一对实际控制。 |
| 数学结论 | 属于 RACBF 执行集，当且仅当这对控制满足联合系统的余量 HOCBF 行且其辅助分量通过辅助行。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.mem_inputs_iff`](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L91) |
| 适用限制 | 两处必须使用同一个辅助输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-002"></a>

### RACBF-002 · 实际输入见证联合上确界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A decision witnesses the joint supremum |
| 来源 | [第 6 章 · 定义 6.2 与式 (6.24)–(6.30)](Chapter6Coverage.md#racbf-definition) |
| 数学假设 | 在当前状态有通过两个执行约束的控制对。 |
| 数学结论 | 式 (6.30) 中的扩展实数上确界非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.sup_nonneg_of_mem`](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L97) |
| 适用限制 | 逆向需要实取或严格正等补充条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-003"></a>

### RACBF-003 · 紧联合输入集上的最大化见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint attainment under compactness |
| 来源 | [第 6 章 · 定义 6.2 与式 (6.24)–(6.30)](Chapter6Coverage.md#racbf-definition) |
| 数学假设 | 给定起点为 $a$ 的定义 6.2 固定增益证书，$a\le t$，当前点属于主链交集，联合候选域紧。 |
| 数学结论 | 存在满足两个约束且达到主行最大值的控制对。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.exists_isMaxOn`](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L103) |
| 适用限制 | 逐点的最大化不提供反馈正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-004"></a>

### RACBF-004 · 增广余量的普通 HOCBF 证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | HOCBF certificate for the augmented margin |
| 来源 | [第 6 章 · 定义 6.2 与式 (6.24)–(6.30)](Chapter6Coverage.md#racbf-definition) |
| 数学假设 | 固定增益 RACBF 证书。 |
| 数学结论 | 将辅助约束去掉后，余量仍满足增广系统的普通 HOCBF 定义。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.margin_hocbf`](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L116) |
| 适用限制 | 扩大后的输入域可能允许违反辅助约束的控制。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-005"></a>

### RACBF-005 · 自治末行的 Lie 展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lie expansion of an autonomous terminal row |
| 来源 | [第 6 章 · 定义 6.2 与式 (6.24)–(6.30)](Chapter6Coverage.md#racbf-definition) |
| 数学假设 | 自治 HOCBF 链在指定时间射线上成立，增益组合项的各阶漂移导数满足逐项可微条件。 |
| 数学结论 | 真实递推末行等于含低阶余项的自治 Lie 导数展开。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.value_eq_expansion`](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L131) |
| 适用限制 | 不适用于显含时间的输出。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-006"></a>

### RACBF-006 · 展开执行条件与联合输入等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint execution by the expanded rows |
| 来源 | [第 6 章 · 定义 6.2 与式 (6.24)–(6.30)](Chapter6Coverage.md#racbf-definition) |
| 数学假设 | 定义 6.2 证书，两条自治链均满足逐项展开条件，当前时刻不早于起点。 |
| 数学结论 | 实际执行集成员等价于物理和辅助输入合法且式 (6.27)、(6.30) 中的两个展开行对该控制对非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.expanded_iff`](../ILeanSafeAutonomyCBF/Adaptive/RACBF.lean#L147) |
| 适用限制 | 只验证给定控制对，未从上确界选择输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-007"></a>

### RACBF-007 · 从双链交集投影到物理不等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical outputs of the joint safe set |
| 来源 | [第 6 章 · 定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) |
| 数学假设 | 阶数为正，增广状态同时属于两个高阶交集。 |
| 数学结论 | 松弛量非负且不超过物理输出，物理输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.safe_outputs`](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L28) |
| 适用限制 | 此处只读出零阶不等式。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-008"></a>

### RACBF-008 · 原书主链交集的闭段保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of the main intersection |
| 来源 | [第 6 章 · 定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) |
| 数学假设 | 定义 6.2 证书，主增益负侧符号正确，给定闭段解的主链初值合格，沿解实际联合输入逐时合格。 |
| 数学结论 | 整个闭段保持式 (6.29) 所列全部主链初值条件。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.region_on`](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L35) |
| 适用限制 | 未要求辅助链初值，不能单独推出物理安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-009"></a>

### RACBF-009 · 辅助高阶交集的闭段保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of the auxiliary intersection |
| 来源 | [第 6 章 · 定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) |
| 数学假设 | 定义 6.2 证书，辅助增益负侧符号正确，给定增广解的辅助链初值完整，实际辅助输入连续时间逐点通过式 (6.27)。 |
| 数学结论 | 该解的辅助分量始终保持全部辅助层非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.aux_on`](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L46) |
| 适用限制 | 仅有松弛变量初值为正一般不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-010"></a>

### RACBF-010 · 定理 6.4 的双链闭段条件版

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Two-chain finite-interval safety |
| 来源 | [第 6 章 · 定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) |
| 数学假设 | 定义 6.2 证书，双链增益满足负侧符号，给定闭段解初始属于双链交集，逐时实际选择满足两行。 |
| 数学结论 | 闭段内全部主链层和全部辅助链层同时保持非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.mem_on`](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L58) |
| 适用限制 | 条件作用于同一增广解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-011"></a>

### RACBF-011 · 独立保证松弛量非负时的安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety from an independent lower bound |
| 来源 | [第 6 章 · 定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) |
| 数学假设 | 主链闭段保持条件成立，沿解另有松弛量全程非负的独立证明。 |
| 数学结论 | 原物理输出在该段非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.physical_of_aux_nonneg`](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L68) |
| 适用限制 | 无需推出辅助高阶量非负，独立下界不能只在起点提供。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-012"></a>

### RACBF-012 · 增广解的物理投影及安全界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection to the physical dynamics |
| 来源 | [第 6 章 · 定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) |
| 数学假设 | 给定双链初值合格、实际逐时执行两行的增广闭段解，证书与符号成立。 |
| 数学结论 | 物理投影满足原动力学，松弛量和物理输出逐时满足零至物理输出的夹逼关系。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.project_on`](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L80) |
| 适用限制 | 实际控制读取同一辅助历史，不能随意更改辅助初态。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-013"></a>

### RACBF-013 · 式 (6.29) 主链交集的前向不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance of the original intersection |
| 来源 | [第 6 章 · 定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) |
| 数学假设 | 证书和主增益负侧符号成立，对每条从主链交集出发的全时解，实际控制对始终可行。 |
| 数学结论 | 原书的主链交集前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.region_invariant`](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L91) |
| 适用限制 | 只涉及主链，不蕴含松弛量的非负性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-014"></a>

### RACBF-014 · 双链交集的前向不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Forward invariance of the joint region |
| 来源 | [第 6 章 · 定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) |
| 数学假设 | 定义 6.2 证书与双链负侧符号，所有从双链交集出发的全时解均执行合格的控制对。 |
| 数学结论 | 主链和辅助链交集共同前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.forwardInvariant`](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L99) |
| 适用限制 | 全时解存在性需要独立验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-015"></a>

### RACBF-015 · 逐状态反馈的充分执行条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance under a pointwise admissible feedback |
| 来源 | [第 6 章 · 定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) |
| 数学假设 | 证书与双链符号成立，给定反馈在起点以后每个时刻、每个状态满足两条执行约束。 |
| 数学结论 | 双链交集对该反馈前向不变。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.forwardInvariant_of_feedback`](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L108) |
| 适用限制 | 要求覆盖全状态空间，强于仅沿解满足条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-016"></a>

### RACBF-016 · 定理 6.4 的物理安全条件版

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical safety along a global joint solution |
| 来源 | [第 6 章 · 定理 6.4 条件版](Chapter6Coverage.md#racbf-safety) |
| 数学假设 | 给定从双链交集出发的全时解，RACBF 证书和符号成立，实际联合控制逐时满足约束。 |
| 数学结论 | 所有后续时刻物理输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.physical`](../ILeanSafeAutonomyCBF/Adaptive/Relaxation.lean#L114) |
| 适用限制 | 不推断解的全局存在或采样最优解可延续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-017"></a>

### RACBF-017 · 余量漂移迭代的分离

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Separation of the drift iterates |
| 来源 | [第 6 章 · 备注 6.4 与辅助输入消元](Chapter6Coverage.md#racbf-adapt) |
| 数学假设 | 固定增益证书，漂移迭代次数不超过相对阶。 |
| 数学结论 | 增广漂移对余量的迭代等于物理输出和辅助输出各自漂移迭代之差。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.iterated_margin`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationInput.lean#L44) |
| 适用限制 | 针对式 (6.26) 的独立动力学，不对非线性增益作分配。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-018"></a>

### RACBF-018 · 辅助输入系数的反号关系

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Opposite auxiliary input coefficients |
| 来源 | [第 6 章 · 备注 6.4 与辅助输入消元](Chapter6Coverage.md#racbf-adapt) |
| 数学假设 | 定义 6.2 证书，时刻在证书时间射线上，状态和输入任意。 |
| 数学结论 | 主链的控制项等于物理最高阶控制项减去辅助链的控制项。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.split_row`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationInput.lean#L58) |
| 适用限制 | 依赖两条链的末层输入系数与相对阶行一致。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-019"></a>

### RACBF-019 · 两条执行行之和消去辅助输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Cancellation in the sum of terminal rows |
| 来源 | [第 6 章 · 备注 6.4 与辅助输入消元](Chapter6Coverage.md#racbf-adapt) |
| 数学假设 | 两行使用同一起点为 $a$ 的定义 6.2 证书，$a\le t$，在同一时刻和状态计算，固定物理控制。 |
| 数学结论 | 末行之和与辅助输入无关，等于将其置零时的两行之和。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.add_rows`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationInput.lean#L76) |
| 适用限制 | 零仅用于求值，不要求零为允许控制。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-020"></a>

### RACBF-020 · 辅助残差的精确区间条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact interval for the auxiliary residual |
| 来源 | [第 6 章 · 备注 6.4 与辅助输入消元](Chapter6Coverage.md#racbf-adapt) |
| 数学假设 | 固定增益证书与实际控制对，时刻在证书时间射线上。 |
| 数学结论 | 联合可行当且仅当两路输入合法且辅助残差处于零与两行之和之间。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.inputs_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationInput.lean#L88) |
| 适用限制 | 辅助输入有硬界时仍需检验对应区间可达。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-021"></a>

### RACBF-021 · 辅助末行的零点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zeroing the auxiliary terminal row |
| 来源 | [第 6 章 · 备注 6.4 与辅助输入消元](Chapter6Coverage.md#racbf-adapt) |
| 数学假设 | 给定起点为 $a$ 的定义 6.2 证书，$a\le t$。该证书保证辅助末层输入系数非零。 |
| 数学结论 | 在整个辅助输入空间中存在使辅助行取零的向量。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.aux_zero`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationInput.lean#L97) |
| 适用限制 | 有额外辅助输入约束时该向量可能不被允许。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-022"></a>

### RACBF-022 · 自由辅助输入下的物理投影充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact projection with free auxiliary actuation |
| 来源 | [第 6 章 · 备注 6.4 与辅助输入消元](Chapter6Coverage.md#racbf-adapt) |
| 数学假设 | 给定起点为 $a$ 的定义 6.2 固定增益证书，$a\le t$，辅助输入的原始取值集为全空间。 |
| 数学结论 | 指定物理输入存在配对辅助输入，当且仅当物理输入合法且两行之和非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.exists_aux_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationInput.lean#L109) |
| 适用限制 | 只描述当前点，未比较不同状态或增益的最优决策。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-023"></a>

### RACBF-023 · 物理输入集紧时的联合最大值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint attainment with compact physical controls |
| 来源 | [第 6 章 · 备注 6.4 与辅助输入消元](Chapter6Coverage.md#racbf-adapt) |
| 数学假设 | 给定起点为 $a$ 的定义 6.2 证书，$a\le t$，当前状态属于主链交集，物理输入集紧，辅助控制自由。 |
| 数学结论 | 存在联合可行的最大化控制对，可同时让辅助末行取零。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.exists_isMaxOn_free`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationInput.lean#L123) |
| 适用限制 | 无需联合候选域紧，结论仍只对当前状态成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-024"></a>

### RACBF-024 · 一阶松弛输出的跟踪误差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order relaxation error |
| 来源 | [第 6 章 · 式 (6.31)–(6.32) 与跟踪](Chapter6Coverage.md#tracking631) |
| 数学假设 | 一个正规形坐标，阶数为一。 |
| 数学结论 | 误差等于辅助输出减参考值。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.error_one`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L36) |
| 适用限制 | 跟踪目标与安全下界是两个量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-025"></a>

### RACBF-025 · 高阶期望反馈和误差展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Moving target expansion |
| 来源 | [第 6 章 · 式 (6.31)–(6.32) 与跟踪](Chapter6Coverage.md#tracking631) |
| 数学假设 | 阶数 m=n+1，n 为正。 |
| 数学结论 | 误差是末坐标与 n 个加权低阶坐标的和，首坐标先减参考值。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.error_eq`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L40) |
| 适用限制 | 代数式对任意增益成立，稳定性另需条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-026"></a>

### RACBF-026 · 移动目标下的误差导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative of the moving error |
| 来源 | [第 6 章 · 式 (6.31)–(6.32) 与跟踪](Chapter6Coverage.md#tracking631) |
| 数学假设 | 当前点满足正规形坐标导数条件。 |
| 数学结论 | 误差沿解的导数表达式为辅助输入加各增益与后继坐标乘积之和。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.NormalAt.derivative`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L60) |
| 适用限制 | 输入采用正规形坐标，变换前的代价须另作核查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-027"></a>

### RACBF-027 · 辅助 CLF 行的准确残差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact auxiliary CLF residual |
| 来源 | [第 6 章 · 式 (6.31)–(6.32) 与跟踪](Chapter6Coverage.md#tracking631) |
| 数学假设 | 辅助动力学满足正规形条件，CLF 取误差平方。 |
| 数学结论 | 式 (6.32) 左侧等于两倍误差乘误差导数，再加衰减率乘误差平方。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.NormalAt.residual`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L80) |
| 适用限制 | 含移动目标导数，不能把时变期望状态当作常量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-028"></a>

### RACBF-028 · 平方跟踪函数的输入退化判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vanishing input row of the squared error |
| 来源 | [第 6 章 · 式 (6.31)–(6.32) 与跟踪](Chapter6Coverage.md#tracking631) |
| 数学假设 | 正规形条件在当前点成立。 |
| 数学结论 | CLF 的输入系数为零当且仅当误差为零。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.NormalAt.degenerate_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L89) |
| 适用限制 | 在误差零集上不能据此断言相对阶为一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-029"></a>

### RACBF-029 · 松弛趋零时跟踪误差趋零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vanishing slack and tracking error |
| 来源 | [第 6 章 · 式 (6.31)–(6.32) 与跟踪](Chapter6Coverage.md#tracking631) |
| 数学假设 | 实际辅助解在半轴满足正衰减率的松弛微分不等式，松弛趋零。 |
| 数学结论 | 跟踪误差趋于零。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.error_tendsto`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L104) |
| 适用限制 | 高阶时还需稳定的低阶动态才能推出位置跟踪。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-030"></a>

### RACBF-030 · 稳定一阶滤波下的位置跟踪

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Position tracking through a stable filter |
| 来源 | [第 6 章 · 式 (6.31)–(6.32) 与跟踪](Chapter6Coverage.md#tracking631) |
| 数学假设 | 位置偏差满足正增益一阶方程，外部驱动趋零。 |
| 数学结论 | 位置收敛到给定常数。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.filter_tendsto`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L113) |
| 适用限制 | 仅用于给定解，无解存在性结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-031"></a>

### RACBF-031 · 正速率级联的收敛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Convergence of a stable cascade |
| 来源 | [第 6 章 · 式 (6.31)–(6.32) 与跟踪](Chapter6Coverage.md#tracking631) |
| 数学假设 | 有限条一阶滤波方程具有正速率，末端信号趋零。 |
| 数学结论 | 级联首端的信号趋零。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.cascade_tendsto`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationTracking.lean#L131) |
| 适用限制 | 需要验证因子分解，各多项式系数为正并不足够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-032"></a>

### RACBF-032 · 逐点程序的硬约束判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Point feasibility via the two hard rows |
| 来源 | [第 6 章 · 式 (6.33) 与执行条件](Chapter6Coverage.md#program631) |
| 数学假设 | 两条屏障行共用同一决策，CLF 松弛无上界。 |
| 数学结论 | 逐点可行等价于存在同时满足屏障和当前输入盒的控制对。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L78) |
| 适用限制 | 不包括对松弛量另设硬上界的模型。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-033"></a>

### RACBF-033 · 改变跟踪目标的逐点等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Retargeting at a fixed state |
| 来源 | [第 6 章 · 式 (6.33) 与执行条件](Chapter6Coverage.md#program631) |
| 数学假设 | 只替换误差函数，保留当前时间、状态和全部硬约束。 |
| 数学结论 | 替换前后逐点可行性等价。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.retarget_iff`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L86) |
| 适用限制 | 不保证最优控制相同，也不比较不同后继状态。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-034"></a>

### RACBF-034 · 固定物理控制的可扩充判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Extending a fixed physical command |
| 来源 | [第 6 章 · 式 (6.33) 与执行条件](Chapter6Coverage.md#program631) |
| 数学假设 | 给定起点为 $a$ 的定义 6.2 证书，$a\le t$，辅助控制自由。 |
| 数学结论 | 给定物理控制可配辅助控制及松弛，当且仅当它满足静态域、当前盒和合并行。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.command_iff`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L92) |
| 适用限制 | 辅助控制受限时还须检验辅助残差的可达区间。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-035"></a>

### RACBF-035 · 时变输入界下的可行性充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility projected onto the moving box |
| 来源 | [第 6 章 · 式 (6.33) 与执行条件](Chapter6Coverage.md#program631) |
| 数学假设 | 给定起点为 $a$ 的定义 6.2 证书，$a\le t$，辅助控制为任意实数。 |
| 数学结论 | 逐点可行等价于静态域与当前盒的交中有一个物理控制使两行之和非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.projected_iff`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L103) |
| 适用限制 | 只对给定时间和状态成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-036"></a>

### RACBF-036 · 有限时域可行过程的安全投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety of a feasible horizon process |
| 来源 | [第 6 章 · 式 (6.33) 与执行条件](Chapter6Coverage.md#program631) |
| 数学假设 | 真实增广解满足全部执行行，两链初值齐全，证书与增益负侧符号成立。 |
| 数学结论 | 整个闭段上物理输出不低于辅助输出，二者均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.FeasibleOn.safe_on`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationQP.lean#L113) |
| 适用限制 | 不要求过程最优，也不推导全局解存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-037"></a>

### RACBF-037 · 联合决策的维数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Dimension of the joint decision |
| 来源 | [第 6 章 · QP 表示、实取与唯一性](Chapter6Coverage.md#geometry631) |
| 数学假设 | 物理输入空间为有限维实向量空间。 |
| 数学结论 | 两个实标量使决策维数从 q 变为 q+2。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.decision_finrank`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L28) |
| 适用限制 | 不度量计算导数和求解所需时间。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-038"></a>

### RACBF-038 · 真实执行行的仿射表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine representation of the frozen constraints |
| 来源 | [第 6 章 · QP 表示、实取与唯一性](Chapter6Coverage.md#geometry631) |
| 数学假设 | 固定时间和状态，以顶层输入系数写出两条屏障行。 |
| 数学结论 | 逐点程序等于静态输入域、两条屏障行、双边盒和一条松弛行的统一程序。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.point_eq`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L55) |
| 适用限制 | 静态域的额外限制仍需保留。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-039"></a>

### RACBF-039 · 完整目标二次性的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadraticity of the frozen cost |
| 来源 | [第 6 章 · QP 表示、实取与唯一性](Chapter6Coverage.md#geometry631) |
| 数学假设 | 两个附加项均为标量平方罚项。 |
| 数学结论 | 完整代价为至多二次的目标当且仅当物理代价具有该形式。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.quadratic_iff`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L89) |
| 适用限制 | 严格递增的标量函数可以产生非二次的物理代价。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-040"></a>

### RACBF-040 · 有限行二次规划判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-row quadratic program criterion |
| 来源 | [第 6 章 · QP 表示、实取与唯一性](Chapter6Coverage.md#geometry631) |
| 数学假设 | 输入空间有限维，盒坐标有限，静态输入均无限制。 |
| 数学结论 | 给定行类型下程序是 QP 当且仅当物理目标是二次目标。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.isQP_iff`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L103) |
| 适用限制 | 该表示本身不保证凸性或可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-041"></a>

### RACBF-041 · 标量辅助控制下的硬域紧性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compactness of the hard domain |
| 来源 | [第 6 章 · QP 表示、实取与唯一性](Chapter6Coverage.md#geometry631) |
| 数学假设 | 给定起点为 $a$ 的定义 6.2 证书，$a\le t$，物理静态域与当前盒的交紧，辅助控制为标量。 |
| 数学结论 | 联合硬可行域紧。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.compact_hard`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L113) |
| 适用限制 | 利用非零辅助行的标量可逆性，未要求松弛坐标有界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-042"></a>

### RACBF-042 · 可行性与最优值实取等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment on every feasible slice |
| 来源 | [第 6 章 · QP 表示、实取与唯一性](Chapter6Coverage.md#geometry631) |
| 数学假设 | 给定起点为 $a$ 的定义 6.2 证书，$a\le t$，物理静态域与当前盒的交紧，物理代价连续。 |
| 数学结论 | 存在逐点最优解当且仅当逐点可行。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.optimum_iff`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L149) |
| 适用限制 | 不推出反馈正则性或积分问题存在最优解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-043"></a>

### RACBF-043 · 联合决策的唯一最优解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique optimal joint decision |
| 来源 | [第 6 章 · QP 表示、实取与唯一性](Chapter6Coverage.md#geometry631) |
| 数学假设 | 给定起点为 $a$ 的定义 6.2 证书，$a\le t$，物理静态域与当前盒的交紧。物理代价连续且在静态域严格凸，辅助域凸，程序可行。 |
| 数学结论 | 正罚权保证物理输入、辅助输入与松弛组成的最优三元组唯一。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.unique_optimum`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationGeometry.lean#L183) |
| 适用限制 | 没有关于未来可行性的推论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-044"></a>

### RACBF-044 · 由逐行变化率得到采样裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lipschitz margins over a hold |
| 来源 | [第 6 章 · 采样保持与递归可行性](Chapter6Coverage.md#recursion631) |
| 数学假设 | 各硬行沿实际保持解在闭段上 Lipschitz，初始余量覆盖常数乘段长。 |
| 数学结论 | 每一行都满足单侧损失预算。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.buffered_of_lipschitz`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeasibility.lean#L46) |
| 适用限制 | 余量增加时对称的 Lipschitz 界可能过强。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-045"></a>

### RACBF-045 · 保持段上的全部硬约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of held hard rows |
| 来源 | [第 6 章 · 采样保持与递归可行性](Chapter6Coverage.md#recursion631) |
| 数学假设 | 采样时控制对满足硬约束，各行单侧损失不超过初始余量。 |
| 数学结论 | 同一控制对在整段内满足硬约束，包括时变输入盒。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.hard_on`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeasibility.lean#L58) |
| 适用限制 | 不要求原松弛量整段可用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-046"></a>

### RACBF-046 · 保持段安全与后继可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safe hold and a feasible successor |
| 来源 | [第 6 章 · 采样保持与递归可行性](Chapter6Coverage.md#recursion631) |
| 数学假设 | 真实保持解从双链初始集合出发，证书、负侧条件及逐行预算成立。 |
| 数学结论 | 整段保持双链和旧控制对的硬约束，终点允许重新选择松弛。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.held_successor`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeasibility.lean#L71) |
| 适用限制 | 须独立保证保持解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-047"></a>

### RACBF-047 · 最优采样控制的有限步递归

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite recursion for all optimal holds |
| 来源 | [第 6 章 · 采样保持与递归可行性](Chapter6Coverage.md#recursion631) |
| 数学假设 | 首点可行且双链初值齐全，物理域紧、代价连续，初态合格，每个最优保持有解，所有解满足损失预算且段末进入下一指定状态域。 |
| 数学结论 | 任意指定有限步内，全部最优分支均能继续执行，采样间安全且末点可行。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.recursive_of_buffered`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeasibility.lean#L102) |
| 适用限制 | 不包含无限时间覆盖或任意采样长度的保证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-048"></a>

### RACBF-048 · 输出观测误差的精确裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact reserve for output error |
| 来源 | [第 6 章 · 备注 6.6 与扰动预算](Chapter6Coverage.md#noise631) |
| 数学假设 | 误差绝对值不超过非负常数，报告值不低于预留量。 |
| 数学结论 | 对所有此类读数保证真值非负当且仅当预留量覆盖误差上界。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.output_reserve_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationNoise.lean#L27) |
| 适用限制 | 误差以输出单位计，不能直接替代动力学扰动界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-049"></a>

### RACBF-049 · 线性增益的逐层扰动预算

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Disturbance budgets for linear gains |
| 来源 | [第 6 章 · 备注 6.6 与扰动预算](Chapter6Coverage.md#noise631) |
| 数学假设 | 各增益为非负斜率线性映射，末级预算为零，本级斜率乘预算覆盖本级损失与下一层预算之和。 |
| 数学结论 | 逐层比较所需的增益条件成立。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.covers_linear`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationNoise.lean#L58) |
| 适用限制 | 这是充分分配规则，未声称一般必要性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-050"></a>

### RACBF-050 · 辅助系统保持正预留量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preserving a shifted auxiliary floor |
| 来源 | [第 6 章 · 备注 6.6 与扰动预算](Chapter6Coverage.md#noise631) |
| 数学假设 | 以辅助输出减预留量为障碍，辅助初值、增益和实际执行行合格，噪声只进入物理通道。 |
| 数学结论 | 整段内辅助输出至少等于预留量。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.reserve_on`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationNoise.lean#L69) |
| 适用限制 | 需重新计算辅助链和允许输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-051"></a>

### RACBF-051 · 物理扰动对层导数的影响

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Rate error from physical sensitivity |
| 来源 | [第 6 章 · 备注 6.6 与扰动预算](Chapter6Coverage.md#noise631) |
| 数学假设 | 物理方向导数算子范数和扰动范数分别有上界。 |
| 数学结论 | 扰动造成的层导数损失受两上界乘积控制。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.rateError_bound`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationNoise.lean#L100) |
| 适用限制 | 界须沿实际轨迹有效。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-052"></a>

### RACBF-052 · 含扰动主链的逐层下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower bounds for disturbed levels |
| 来源 | [第 6 章 · 备注 6.6 与扰动预算](Chapter6Coverage.md#noise631) |
| 数学假设 | 满足受扰动力学、主链初值、各层方向导数损失界、预算覆盖和标称末行非负。 |
| 数学结论 | 每一层在闭段上不低于该层预算的负值。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.levels_on`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationNoise.lean#L129) |
| 适用限制 | 并未保持标称主链集合的全部非负条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-053"></a>

### RACBF-053 · 预留量下的物理安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical safety with a reserve |
| 来源 | [第 6 章 · 备注 6.6 与扰动预算](Chapter6Coverage.md#noise631) |
| 数学假设 | 逐层下界定理的条件成立，辅助输出下界覆盖第零层预算。 |
| 数学结论 | 实际物理输出在闭段非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.physical_of_reserve`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationNoise.lean#L170) |
| 适用限制 | 仍须证明实际联合控制存在并执行两条对应约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-054"></a>

### RACBF-054 · 一级鲁棒下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Worst-case first level |
| 来源 | [第 6 章 · 第 6.3.3 节二阶双链与扰动](Chapter6Coverage.md#robust633) |
| 数学假设 | 速度通道误差位于以零为中心的闭区间，半径非负。 |
| 数学结论 | 主链一级下包络非负，当且仅当所有允许误差下实际一级均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.level_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationGap.lean#L35) |
| 适用限制 | 状态须可用，未将测量反馈误差混入动力学。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-055"></a>

### RACBF-055 · 主链鲁棒末行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust terminal row |
| 来源 | [第 6 章 · 第 6.3.3 节二阶双链与扰动](Chapter6Coverage.md#robust633) |
| 数学假设 | 固定控制对，第一主增益和两个扰动半径非负，允许误差取遍矩形。 |
| 数学结论 | 收紧行非负等价于对全部误差满足下包络导数不等式。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.main_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationGap.lean#L46) |
| 适用限制 | 微分的是状态下包络，不需要噪声可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-056"></a>

### RACBF-056 · 双链受扰安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety for two disturbed chains |
| 来源 | [第 6 章 · 第 6.3.3 节二阶双链与扰动](Chapter6Coverage.md#robust633) |
| 数学假设 | 给定闭段实际解、非负线性增益、四个合格初值、两通道扰动界及整段双末行。 |
| 数学结论 | 两链各层保持非负，实际一级合格且物理间距余量至少为辅助下界。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.safe_on`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationGap.lean#L62) |
| 适用限制 | 要推出物理安全还需辅助下界非负。解存在及采样间执行须独立核验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-057"></a>

### RACBF-057 · 有界辅助输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Bounded auxiliary actuation |
| 来源 | [第 6 章 · 第 6.3.3 节物理输入投影](Chapter6Coverage.md#projection633) |
| 数学假设 | 固定物理加速度，辅助输入另受上下界限制。 |
| 数学结论 | 存在满足两条末行的辅助输入，当且仅当两个下界的最大值不超过两个上界的最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.bounded_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationProjection.lean#L30) |
| 适用限制 | 限于冻结的二阶加性辅助模型。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-058"></a>

### RACBF-058 · 消去辅助加速度

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Eliminating auxiliary acceleration |
| 来源 | [第 6 章 · 第 6.3.3 节物理输入投影](Chapter6Coverage.md#projection633) |
| 数学假设 | 辅助输入可在实数域选择，两链末行中其系数分别为负一和正一。 |
| 数学结论 | 两行有共同辅助输入当且仅当净加速度不超过显式上界，允许两链增益不同。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.exists_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationProjection.lean#L48) |
| 适用限制 | 只消去辅助输入，另需检查物理输入域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-059"></a>

### RACBF-059 · 最大制动判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility at maximum braking |
| 来源 | [第 6 章 · 第 6.3.3 节物理输入投影](Chapter6Coverage.md#projection633) |
| 数学假设 | 物理力属于给定闭区间，净加速度关于力单调不减，辅助输入自由。 |
| 数学结论 | 逐点可行当且仅当力区间非空且左端加速度满足上界。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.box_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationProjection.lean#L59) |
| 适用限制 | 额外硬约束必须另行求交，保持区间还须检查时变力界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-060"></a>

### RACBF-060 · 同增益消元

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Matched-gain cancellation |
| 来源 | [第 6 章 · 第 6.3.3 节物理输入投影](Chapter6Coverage.md#projection633) |
| 数学假设 | 主辅两级分别使用相同线性增益，辅助障碍已平移。 |
| 数学结论 | 上界中的辅助状态和辅助速度抵消，物理间距余量减去预留量。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.matched`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationProjection.lean#L68) |
| 适用限制 | 增益不同须保留一般式的状态项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-061"></a>

### RACBF-061 · 预留与扰动的余量损失

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reserve and disturbance losses |
| 来源 | [第 6 章 · 第 6.3.3 节物理输入投影](Chapter6Coverage.md#projection633) |
| 数学假设 | 采用相同的两级线性增益和双通道收紧行。 |
| 数学结论 | 相对名义 HOCBF 上限的代数差等于增益乘积乘预留量、加速度预算及增益和乘速度预算之和。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.loss`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationProjection.lean#L77) |
| 适用限制 | 解释为非负损失需相应参数非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-062"></a>

### RACBF-062 · 同增益输入域包含

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Matched-gain input inclusion |
| 来源 | [第 6 章 · 第 6.3.3 节物理输入投影](Chapter6Coverage.md#projection633) |
| 数学假设 | 同一物理输入域、加速度函数和扰动预算，增益乘积与预留量之积非负。 |
| 数学结论 | 双链消元后的输入域包含于无预留的同增益 HOCBF 输入域。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.subset`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationProjection.lean#L87) |
| 适用限制 | 只比较状态固定时的输入集合。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-063"></a>

### RACBF-063 · 输入域真包含判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strictness of physical input inclusion |
| 来源 | [第 6 章 · 第 6.3.3 节物理输入投影](Chapter6Coverage.md#projection633) |
| 数学假设 | 同增益输入域包含条件成立。 |
| 数学结论 | 真包含当且仅当存在合法物理输入的加速度落在被删去的左开右闭区间。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.strict_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationProjection.lean#L97) |
| 适用限制 | 正预留量本身不保证存在这样的输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-064"></a>

### RACBF-064 · 零阶保持下辅助输入响应系数的正性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive response to held auxiliary acceleration |
| 来源 | [第 6 章 · 第 6.3.3 节的两行联合保持](Chapter6Coverage.md#joint-hold) |
| 数学假设 | 两个增益与局部时间非负。 |
| 数学结论 | 常值辅助加速度的响应系数严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.response_pos`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationHold.lean#L30) |
| 适用限制 | 用于两条二阶线性增益约束的消元。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-065"></a>

### RACBF-065 · 保持辅助硬行等价于逐时下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise lower bound from the held auxiliary row |
| 来源 | [第 6 章 · 第 6.3.3 节的两行联合保持](Chapter6Coverage.md#joint-hold) |
| 数学假设 | 辅助增益及局部时间非负。辅助状态从给定位置和速度按恒加速度演化。 |
| 数学结论 | 辅助末行合格当且仅当所选加速度不低于该时刻的显式下界。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.aux_hold_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationHold.lean#L37) |
| 适用限制 | 单个时刻的代数结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-066"></a>

### RACBF-066 · 保持主硬行等价于逐时上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise upper bound from the held main row |
| 来源 | [第 6 章 · 第 6.3.3 节的两行联合保持](Chapter6Coverage.md#joint-hold) |
| 数学假设 | 主链增益及局部时间非负。给定物理状态与名义加速度。 |
| 数学结论 | 主链鲁棒末行合格当且仅当辅助加速度不高于该时刻的显式上界。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.main_hold_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationHold.lean#L45) |
| 适用限制 | 物理数据必须对应实际轨迹，扰动项已在行内扣除。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-067"></a>

### RACBF-067 · 初始辅助速度为零时下界随时间单调

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Monotone auxiliary floor from rest |
| 来源 | [第 6 章 · 第 6.3.3 节的两行联合保持](Chapter6Coverage.md#joint-hold) |
| 数学假设 | 辅助增益非负，初始辅助位置不低于预留值，初速度为零，两个时刻非负且有序。 |
| 数学结论 | 较晚时刻要求的辅助输入下界不小于较早时刻。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.lowerAt_mono`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationHold.lean#L53) |
| 适用限制 | 非零初始辅助速度须重新核查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-068"></a>

### RACBF-068 · 由终点下界判定整段辅助行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Endpoint test for the entire auxiliary row |
| 来源 | [第 6 章 · 第 6.3.3 节的两行联合保持](Chapter6Coverage.md#joint-hold) |
| 数学假设 | 初始辅助速度为零，初始位置不低于预留值，辅助增益及段长非负。 |
| 数学结论 | 全闭段辅助行合格当且仅当辅助加速度至少达到终点下界。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.aux_on_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationHold.lean#L65) |
| 适用限制 | 终点检验只对辅助行给出等价判据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-069"></a>

### RACBF-069 · 同一保持命令满足两条硬行的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint bounds for one held command |
| 来源 | [第 6 章 · 第 6.3.3 节的两行联合保持](Chapter6Coverage.md#joint-hold) |
| 数学假设 | 两链增益非负，固定物理输入及对应的物理路径族。 |
| 数学结论 | 同一常数辅助输入满足联合保持条件等价于整段物理输入合法，且逐时满足辅助下界及所有路径的主行上界。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.jointHold_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationHold.lean#L86) |
| 适用限制 | 未断言物理解存在或可跨段延续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-070"></a>

### RACBF-070 · 用跨时刻比较消去共同辅助输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Elimination of the common input across times |
| 来源 | [第 6 章 · 第 6.3.3 节的两行联合保持](Chapter6Coverage.md#joint-hold) |
| 数学假设 | 两链增益和段长非负，物理路径族非空且固定，不随辅助输入变化。 |
| 数学结论 | 存在全段共用的常数辅助输入当且仅当物理输入整段合法，且任一时刻的下界均不超过任一时刻任何路径的上界。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.exists_jointHold_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationHold.lean#L97) |
| 适用限制 | 未添加额外辅助输入盒。只在同一时刻比较两个界不充分。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-071"></a>

### RACBF-071 · 从静止辅助状态构造全段共同输入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Canonical common input from rest |
| 来源 | [第 6 章 · 第 6.3.3 节的两行联合保持](Chapter6Coverage.md#joint-hold) |
| 数学假设 | 辅助初速度为零，初始辅助位置不低于预留值，两链增益与段长非负。 |
| 数学结论 | 存在共同辅助加速度当且仅当把该加速度取为终点辅助下界即可满足整段联合约束。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.jointHold_rest_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationHold.lean#L124) |
| 适用限制 | 只保证该选择可行，未声称它最小化代价。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-072"></a>

### RACBF-072 · 由指定初态的存在见证得到 RACBF 全时安全解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A safe RACBF solution from a given start |
| 来源 | [第 6 章 · 定理 6.1 与 6.4 的全时解存在性](Chapter6Coverage.md#adaptive-existence) |
| 数学假设 | 有定理 6.4 的证书、增益符号及双链完整初值。合格起点的全时解上，同一控制对满足两条约束，且指定初态有全时解。 |
| 数学结论 | 存在从该初态出发的全时联合解，两链均保持安全，物理输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.exists_safe`](../ILeanSafeAutonomyCBF/Adaptive/Existence.lean#L68) |
| 适用限制 | 存在性可限制在给定初始域，不自动扩展到整个主链区域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-073"></a>

### RACBF-073 · 一致状态 Lipschitz 条件下的 RACBF 全时安全解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | RACBF global safety under a uniform state Lipschitz bound |
| 来源 | [第 6 章 · 定理 6.1 与 6.4 的全时解存在性](Chapter6Coverage.md#adaptive-existence) |
| 数学假设 | 两状态空间完备，联合闭环对状态一致全局 Lipschitz、对时间连续。有证书、正确增益符号、逐状态两行执行及双链完整初值。 |
| 数学结论 | 从指定初态得到全时解、联合安全和物理输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.IsRACBFWith.exists_safe_of_lipschitz`](../ILeanSafeAutonomyCBF/Adaptive/Existence.lean#L79) |
| 适用限制 | 只对反馈施加全局 Lipschitz 条件仍可能有限时间逃逸，见[反例 134](Assumptions.md#racbf-134)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-074"></a>

### RACBF-074 · 由 RACBF 可行过程得到跟踪微分不等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Tracking inequality for an executed RACBF process |
| 来源 | [第 6 章 · 跟踪误差与内部状态收敛](Chapter6Coverage.md#tracking-convergence) |
| 数学假设 | 闭区间上有联合可行过程，误差平方在当前辅助状态处可微。 |
| 数学结论 | 误差平方沿轨迹有区间内导数，导数加衰减率乘该平方不超过当前决策的松弛量。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Design.FeasibleOn.tracking`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveTracking.lean#L46) |
| 适用限制 | 一般设计允许任意误差。缺少链式法则的适用条件时会有[反例 137](Assumptions.md#racbf-137)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-075"></a>

### RACBF-075 · 半空间投影后的主行值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Value of the principal row after projection |
| 来源 | [第 6 章 · 最优反馈的局部正则性](Chapter6Coverage.md#racbf-feedback) |
| 数学假设 | 主行写成 $a u+b\nu\ge d$，$a^2+b^2>0$。 |
| 数学结论 | 原点在该半空间上的投影使左侧等于 $\max(0,d)$。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Halfspace.row`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeedback.lean#L30) |
| 适用限制 | 仅计算主行，其他约束仍需检验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-076"></a>

### RACBF-076 · 相对投影点的代价差下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic growth from the half-space projection |
| 来源 | [第 6 章 · 最优反馈的局部正则性](Chapter6Coverage.md#racbf-feedback) |
| 数学假设 | 法向量非零，输入代价为 $u^2+\nu^2$，比较点满足主行。 |
| 数学结论 | 比较点比零松弛投影多付的代价，至少为两个输入偏差的平方和加上比较点的松弛罚项。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Halfspace.cost_gap`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeedback.lean#L39) |
| 适用限制 | 该估计不要求投影已经满足其余约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-077"></a>

### RACBF-077 · 完整冻结程序的唯一投影解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact optimizer of the full frozen problem |
| 来源 | [第 6 章 · 最优反馈的局部正则性](Chapter6Coverage.md#racbf-feedback) |
| 数学假设 | 法向量非零，输入代价为两输入平方和，松弛罚权严格为正，所有可行决策满足主行，零松弛投影满足完整程序。 |
| 数学结论 | 决策最优当且仅当等于该投影并取零松弛。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Halfspace.optimal_iff`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeedback.lean#L66) |
| 适用限制 | 投影若违反任一其他硬行或软行，不能应用本定理。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-078"></a>

### RACBF-078 · 变法向量半空间投影的局部 Lipschitz 性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local Lipschitz regularity of a moving half-space projection |
| 来源 | [第 6 章 · 最优反馈的局部正则性](Chapter6Coverage.md#racbf-feedback) |
| 数学假设 | 法向量的两个坐标和阈值在参数域上局部 Lipschitz，法向量逐点非零。 |
| 数学结论 | 投影三元组在给定域上局部 Lipschitz，包含阈值过零的切换点。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Halfspace.locallyLipschitzOn`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeedback.lean#L93) |
| 适用限制 | 未假设整个域上有统一的正常数下界，结论也是局部的。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-079"></a>

### RACBF-079 · 单半空间投影下最优反馈的局部 Lipschitz 性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local Lipschitz regularity of every optimal selection |
| 来源 | [第 6 章 · 最优反馈的局部正则性](Chapter6Coverage.md#racbf-feedback) |
| 数学假设 | 同一参数域满足 [RACBF-078](#racbf-078) 的正则性条件，每个冻结程序满足 [RACBF-077](#racbf-077) 的代价与完整可行条件。 |
| 数学结论 | 在该域上逐点最优的任意三元组选择都局部 Lipschitz。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Halfspace.feedback`](../ILeanSafeAutonomyCBF/Synthesis/RelaxationFeedback.lean#L120) |
| 适用限制 | 域可为状态切片。该结论不自动给出沿轨迹的全时控制信号正则性。见[反例 139](Assumptions.md#racbf-139)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-080"></a>

### RACBF-080 · 严格双链合格蕴含低层合格

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict qualification implies qualification |
| 来源 | [第 6 章 · 双链全域冻结可行性](Chapter6Coverage.md#racbf-threshold) |
| 数学假设 | 两条链的零层和一级均严格为正。 |
| 数学结论 | 同一状态满足四个非严格低层不等式。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.StrictQualified.qualified`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L44) |
| 适用限制 | 未包含速度范围和控制输入的存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-081"></a>

### RACBF-081 · 同增益冻结余量的精确分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact excess above the speed envelope |
| 来源 | [第 6 章 · 双链全域冻结可行性](Chapter6Coverage.md#racbf-threshold) |
| 数学假设 | 两条链分别使用相同的一级、末级增益 $k,j$，相对速度为 $v_p-v$，最小加速度为 $a(v)$。 |
| 数学结论 | 联合余量等于 $g(v)+j(H+J)$，其中 $g(v)=k(v_p-v-\rho)-\sigma-a(v)$。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.margin_identity`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L50) |
| 适用限制 | 纯代数恒等式。将余量符号解释为可行性须另证逐点消元。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-082"></a>

### RACBF-082 · 合格域上的逐速度余量下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Speed-wise lower bound on qualified margins |
| 来源 | [第 6 章 · 双链全域冻结可行性](Chapter6Coverage.md#racbf-threshold) |
| 数学假设 | 同增益，末级增益 $j\ge0$，四个低层不等式均成立。 |
| 数学结论 | 联合余量不小于速度函数 $g(v)$。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.margin_lower`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L58) |
| 适用限制 | 在该速度上达到下界还需要合格状态见证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-083"></a>

### RACBF-083 · 冻结余量达到速度下界的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality in the speed-wise bound |
| 来源 | [第 6 章 · 双链全域冻结可行性](Chapter6Coverage.md#racbf-threshold) |
| 数学假设 | 低层合格，末级增益 $j>0$。 |
| 数学结论 | 余量等于 $g(v)$ 当且仅当主、辅链一级值同时为零。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.margin_eq_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L64) |
| 适用限制 | 结论只刻画给定速度下的等号条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-084"></a>

### RACBF-084 · 速度下界的双链等号状态

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Qualified state attaining the envelope |
| 来源 | [第 6 章 · 双链全域冻结可行性](Chapter6Coverage.md#racbf-threshold) |
| 数学假设 | $k>0$，速度 $V$ 满足 $v_p-V-\rho\le0$。 |
| 数学结论 | 令 $r=r_a,q=0,b=r_a-(v_p-V-\rho)/k$，则状态合格且联合余量等于 $g(V)$。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.boundary_state`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L72) |
| 适用限制 | 此时低层允许取零。额外间距或辅助状态限制可能排除这个见证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-085"></a>

### RACBF-085 · 全体合格状态上联合余量的最小值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Least joint margin on the qualified domain |
| 来源 | [第 6 章 · 双链全域冻结可行性](Chapter6Coverage.md#racbf-threshold) |
| 数学假设 | $k>0,j\ge0$，速度集合内有 $V$ 使 $g$ 最小且 $v_p-V-\rho\le0$。 |
| 数学结论 | $g(V)$ 是全部合格状态的联合余量集合的最小元素。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.margin_minimum`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L88) |
| 适用限制 | 无需速度域紧致，须证明最小速度项的实取。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-086"></a>

### RACBF-086 · 负下界下的严格合格失效见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strictly qualified witness of negative margin |
| 来源 | [第 6 章 · 双链全域冻结可行性](Chapter6Coverage.md#racbf-threshold) |
| 数学假设 | $k,j>0$，$v_p-V-\rho\le0$ 且 $g(V)<0$。 |
| 数学结论 | 可保持速度 $V$，构造两链四个低层值均严格为正而余量仍为负的状态。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.strict_failure`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L101) |
| 适用限制 | 速度可位于上边界。见[反例 143](Assumptions.md#racbf-143)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-087"></a>

### RACBF-087 · 双链合格域的全域冻结可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform feasibility on the qualified domain |
| 来源 | [第 6 章 · 双链全域冻结可行性](Chapter6Coverage.md#racbf-threshold) |
| 数学假设 | $k,j>0$，$g$ 在速度域内的 $V$ 处取到最小值，$v_p-V-\rho\le0$，逐点可行性等价于 $a(v)$ 不超过联合上限。 |
| 数学结论 | 每个合格状态均有可行决策当且仅当 $g(V)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.uniform_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L126) |
| 适用限制 | 逐状态选取决策，未要求同一决策覆盖全域，也不保证保持或后继可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-088"></a>

### RACBF-088 · 严格双链合格域的全域冻结可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform feasibility on the strictly qualified domain |
| 来源 | [第 6 章 · 双链全域冻结可行性](Chapter6Coverage.md#racbf-threshold) |
| 数学假设 | 与 [RACBF-087](#racbf-087) 相同的增益、速度域和逐点判据。 |
| 数学结论 | 仅要求四个低层值严格为正的状态逐点可行，充要条件仍为 $g(V)\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.uniform_strict_iff`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationThreshold.lean#L141) |
| 适用限制 | 严格化不改变速度域。严格域未必含达到最小余量的点，必要性使用 [RACBF-086](#racbf-086)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-089"></a>

### RACBF-089 · 沿实际路径的联合余量导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative of the joint feasibility margin |
| 来源 | [第 6 章 · 保持段末的重新求解](Chapter6Coverage.md#racbf-exit) |
| 数学假设 | 固定四个增益、预留量与扰动预算。间距、相对速度、辅助位移和速度以及最小可用加速度在同一集合上可微。 |
| 数学结论 | 联合上限减去最小加速度的导数由 `marginRate` 给出，保留两组增益不同时的辅助状态项。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.hasDerivWithinAt_margin`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationStep.lean#L30) |
| 适用限制 | 最小加速度须沿实际路径求导，不能只固定当前速度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-090"></a>

### RACBF-090 · 闭保持段上的余量上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Upper estimate on a closed hold |
| 来源 | [第 6 章 · 保持段末的重新求解](Chapter6Coverage.md#racbf-exit) |
| 数学假设 | 标量函数 $m$ 在 $[0,T]$ 内有相对导数，且处处不超过 $c$。 |
| 数学结论 | 任意 $t\in[0,T]$ 满足 $m(t)\le m(0)+ct$。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.margin_upper`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationStep.lean#L44) |
| 适用限制 | 上界为负可排除非负余量，上界非负不能保证可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-091"></a>

### RACBF-091 · 闭保持段上的余量下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower estimate on a closed hold |
| 来源 | [第 6 章 · 保持段末的重新求解](Chapter6Coverage.md#racbf-exit) |
| 数学假设 | 标量函数 $m$ 在 $[0,T]$ 内有相对导数，且处处不低于 $c$。 |
| 数学结论 | 任意 $t\in[0,T]$ 满足 $m(0)+ct\le m(t)$。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.margin_lower_on`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationStep.lean#L59) |
| 适用限制 | 仅约束所选标量，需要另外证明低层条件和物理解存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-092"></a>

### RACBF-092 · 余量损失导致后继不可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Infeasibility of a fresh endpoint solve |
| 来源 | [第 6 章 · 保持段末的重新求解](Chapter6Coverage.md#racbf-exit) |
| 数学假设 | $T\ge0$，满足 [RACBF-090](#racbf-090) 的导数上界，$m(0)+cT<0$，终点可行与 $m(T)\ge0$ 等价。 |
| 数学结论 | 终点程序无可行解，即使允许重选输入。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.step_failure`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationStep.lean#L66) |
| 适用限制 | 对全部起点决策的结论需逐一覆盖全部实际解并排除空真，见[反例 144](Assumptions.md#racbf-144)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="racbf-093"></a>

### RACBF-093 · 初始余量足以保证终点重求解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sufficient reserve for a fresh endpoint solve |
| 来源 | [第 6 章 · 保持段末的重新求解](Chapter6Coverage.md#racbf-exit) |
| 数学假设 | $T\ge0$，满足 [RACBF-091](#racbf-091) 的导数下界，$m(0)+cT\ge0$，终点可行与 $m(T)\ge0$ 等价。 |
| 数学结论 | 终点存在可行决策，允许临界等号。 |
| Lean 声明 | [`SafeAutonomyCBF.RACBF.Gap.step_feasible`](../ILeanSafeAutonomyCBF/Adaptive/RelaxationStep.lean#L73) |
| 适用限制 | 未保证原输入全段有效。多步递归另需可延续条件，见[备用反馈](Chapter6Coverage.md#racbf-exit)。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 自适应方法的理论比较 ADA

<a id="ada-001"></a>

### ADA-001 · 指定物理输入的自由罚权消元

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical projection with a free multiplier |
| 来源 | [第 6 章 · 物理输入投影](Chapter6Coverage.md#projection632) |
| 数学假设 | 给定式 (6.22) 型程序和物理输入 u，末罚权非负无上界，每个松弛量只有独立下界。 |
| 数学结论 | 存在同一辅助向量通过硬域，且零权偏置非负或斜率严格正，恰好等价于 u 可执行。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.free_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveComparison.lean#L36) |
| 适用限制 | 上确界非负不能替代共同见证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-002"></a>

### ADA-002 · 受限罚权的精确投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact projection under a multiplier cap |
| 来源 | [第 6 章 · 物理输入投影](Chapter6Coverage.md#projection632) |
| 数学假设 | 在原程序另加非负上界 M。 |
| 数学结论 | 存在同一硬域见证使偏置加 M 乘斜率正部非负，恰好等价于物理输入可行。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.capped_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveComparison.lean#L59) |
| 适用限制 | 上界是额外限制，目标中的归一化尺度不产生此约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-003"></a>

### ADA-003 · 正斜率下覆盖整个物理域

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full physical coverage at positive slope |
| 来源 | [第 6 章 · 物理输入投影](Chapter6Coverage.md#projection632) |
| 数学假设 | PACBF 逐点程序的硬域非空，末罚权的系数严格正。 |
| 数学结论 | 无上界的非负末罚权使投影等于静态物理域与当前输入盒的交集。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.full_box`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveComparison.lean#L85) |
| 适用限制 | 结论不含最优性和后继可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-004"></a>

### ADA-004 · 两种逐点投影的包含与相等判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Inclusion and equality of the two command projections |
| 来源 | [第 6 章 · 物理输入投影](Chapter6Coverage.md#projection632) |
| 数学假设 | 固定 $t,x$，两侧 `plant` 和 `bounds` 分别相等。PACBF 末罚权无额外上界，系数严格为正，联合硬域非空。RACBF 有从 $a$ 开始的证书，$a\le t$ 且辅助输入自由。见[七个显式前提](Chapter6Coverage.md#projection632)。 |
| 数学结论 | RACBF 投影包含于 PACBF 投影。严格包含等价于合并行在域内某处为负，相等等价于在域内处处非负。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.comparison`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveComparison.lean#L99) |
| 适用限制 | 无须[完整 PACBF 证书](../Tests/AdaptiveComparisonPremises.lean#L54)。比较相同安全任务时应另核对物理障碍和阶数，不能反推轨迹优劣。见[独立下游调用](LibraryUsage.md#ada-004-call)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-005"></a>

### ADA-005 · 区间截取后的包含判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Inclusion after clipping thresholds |
| 来源 | [第 6 章 · 物理输入投影](Chapter6Coverage.md#projection632) |
| 数学假设 | 两下界与同一实数输入盒相交，允许空盒。 |
| 数学结论 | 左集合为空或右截断下界不超过左截断下界，恰好给出包含。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.cut_subset_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveComparison.lean#L128) |
| 适用限制 | 仅适用标量下界行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-006"></a>

### ADA-006 · 区间截取后的真包含判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict inclusion after clipping thresholds |
| 来源 | [第 6 章 · 物理输入投影](Chapter6Coverage.md#projection632) |
| 数学假设 | 两个下界作用于同一个闭区间。 |
| 数学结论 | 左集合真包含于右集合当且仅当右集合非空且其截断下界严格更低。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.cut_strict_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveComparison.lean#L137) |
| 适用限制 | 原始阈值不同仍可能被同一盒界截平。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-007"></a>

### ADA-007 · 区间截取后的相等判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality after clipping thresholds |
| 来源 | [第 6 章 · 物理输入投影](Chapter6Coverage.md#projection632) |
| 数学假设 | 两投影分别由同一标量输入盒和一个下界给出。 |
| 数学结论 | 投影相等恰当且仅当截断下界相同或两集合均为空。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.cut_eq_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveComparison.lean#L143) |
| 适用限制 | 两者均空时无实际输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-008"></a>

### ADA-008 · 共同线性增益的轨迹消元

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Trajectory elimination for a common linear gain |
| 来源 | [第 6 章 · 整段轨迹比较](Chapter6Coverage.md#trajectory632) |
| 数学假设 | 给定标量路径、速度与同一斜率 k，辅助积分器输入及合格初值可选。 |
| 数学结论 | 轨迹可提升等价于实际导数成立、输出非负且速度加 k 倍输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.linear_trace_iff`](../ILeanSafeAutonomyCBF/Adaptive/ComparisonTrajectory.lean#L41) |
| 适用限制 | 代数式允许任意 k，作为 Class K 需 k 正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-009"></a>

### ADA-009 · 固定双增益给出统一常数罚权

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A constant multiplier from two fixed gains |
| 来源 | [第 6 章 · 整段轨迹比较](Chapter6Coverage.md#trajectory632) |
| 数学假设 | 同一条 RACBF 轨迹的两组增益在非负射线上满足项目 Class K。 |
| 数学结论 | 存在一个正常数使整条轨迹的恒等增益 PACBF 行成立。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.RelaxationTrace.exists_constant`](../ILeanSafeAutonomyCBF/Adaptive/ComparisonTrajectory.lean#L66) |
| 适用限制 | 使用两组固定 Lipschitz 上界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-010"></a>

### ADA-010 · 从松弛轨迹到罚权轨迹

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer to a continuous penalty trace |
| 来源 | [第 6 章 · 整段轨迹比较](Chapter6Coverage.md#trajectory632) |
| 数学假设 | 两条固定的项目 Class K 增益和合格的一阶松弛轨迹。 |
| 数学结论 | 同一物理路径可由连续非负罚权接受。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.RelaxationTrace.penalty`](../ILeanSafeAutonomyCBF/Adaptive/ComparisonTrajectory.lean#L82) |
| 适用限制 | 未限制末罚权大小或附加优化要求。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-011"></a>

### ADA-011 · 松弛提升与一致有界罚权等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Fixed gains versus a uniformly bounded penalty |
| 来源 | [第 6 章 · 整段轨迹比较](Chapter6Coverage.md#trajectory632) |
| 数学假设 | 给定非负标量路径和实际相对导数，允许选择两组固定的项目 Class K 增益。 |
| 数学结论 | 存在合格松弛轨迹当且仅当存在整段统一有界的非负罚权满足实际行。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.relaxation_iff_bounded_penalty`](../ILeanSafeAutonomyCBF/Adaptive/ComparisonTrajectory.lean#L90) |
| 适用限制 | 辅助输入自由，反向不要求给定罚权连续，也不保持指定辅助初值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-012"></a>

### ADA-012 · 射线上的连续罚权与严格正性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuous multiplier on a ray |
| 来源 | [第 6 章 · 整段轨迹比较](Chapter6Coverage.md#trajectory632) |
| 数学假设 | 一阶输出初值严格正，沿闭射线有给定连续速度。 |
| 数学结论 | 存在连续非负罚权满足恒等增益执行行当且仅当输出始终严格正。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.penalty_iff_positive`](../ILeanSafeAutonomyCBF/Adaptive/ComparisonTrajectory.lean#L112) |
| 适用限制 | 不要求全时统一上界，不能直接推广到高阶。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-013"></a>

### ADA-013 · 有限闭段上两种设计的接受范围

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order acceptance on a compact interval |
| 来源 | [第 6 章 · 整段轨迹比较](Chapter6Coverage.md#trajectory632) |
| 数学假设 | 正初值和实际连续速度，允许按路径和时域选参。 |
| 数学结论 | 连续非负罚权可行、存在共同固定正斜率的松弛提升分别等价于整段严格正。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.finite_comparison`](../ILeanSafeAutonomyCBF/Adaptive/ComparisonTrajectory.lean#L121) |
| 适用限制 | 不保证一个斜率适用所有路径或所有时域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-014"></a>

### ADA-014 · 全称递归保证给出一条成功分支

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A branch from universal recursion |
| 来源 | [第 6 章 · 递归可行性迁移](Chapter6Coverage.md#recursion632) |
| 数学假设 | 所有最优执行的递归条件成立，逐层要求最优解和执行存在。 |
| 数学结论 | 至少一条合格的最优执行到达可行终点。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.some_of_all`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveSimulation.lean#L50) |
| 适用限制 | 并列最优时反方向可能失败。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-015"></a>

### ADA-015 · 存在型递归可行性迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of one successful run |
| 来源 | [第 6 章 · 递归可行性迁移](Chapter6Coverage.md#recursion632) |
| 数学假设 | 关联状态有相同物理分量，源端每条合格最优执行在目标端有同物理命令的合格最优匹配，后继关联且终点可行性迁移。 |
| 数学结论 | 在给定步数预算内，源端一条成功分支推出目标端存在成功分支。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.some_transfer`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveSimulation.lean#L69) |
| 适用限制 | 匹配可依赖所选执行，不提供在线策略。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-016"></a>

### ADA-016 · 全称递归可行性迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer for every optimal execution |
| 来源 | [第 6 章 · 递归可行性迁移](Chapter6Coverage.md#recursion632) |
| 数学假设 | 初态关联，$k+n\le T$，源端有 $n$ 步全称保证。关联节点上可行性从源端传至目标端。在每个 $i<T$ 的关联节点，源端最优实取蕴含目标端最优实取。对每个目标最优决策 $v$，先选物理指令相同的源最优决策 $w$。若 $w$ 有执行，则 $v$ 也有执行。对 $v$ 的每条执行 $g$，同一个 $w$ 都有匹配执行 $h$，且 $h$ 合格蕴含 $g$ 合格与后继关联。 |
| 数学结论 | 目标端满足 $n$ 步全称保证。每个非末节点都有最优决策，每个最优决策都有执行，所有执行均合格且终点可行。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.all_transfer`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveSimulation.lean#L87) |
| 适用限制 | 只给逐点集合包含或单一前向匹配均不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-017"></a>

### ADA-017 · 罚权程序递归接口的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Penalty recursion interface |
| 来源 | [第 6 章 · 递归可行性迁移](Chapter6Coverage.md#recursion632) |
| 数学假设 | 传入同一族 PACBF 程序与端点转移关系。 |
| 数学结论 | 统一模型的全称递归恰好等价于原 PACBF 程序的递归谓词。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.penalty_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveSimulation.lean#L125) |
| 适用限制 | 仅保证所给端点关系的递归语义。另证真实分支覆盖、逐扰动有解与每条解的整段检查，见 [ADA-035](#ada-035)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-018"></a>

### ADA-018 · 松弛保持递归接口的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Relaxation recursion interface |
| 来源 | [第 6 章 · 递归可行性迁移](Chapter6Coverage.md#recursion632) |
| 数学假设 | 固定 RACBF 设计和采样时刻函数。 |
| 数学结论 | 统一模型保留最优实取、所有实际保持解的全段硬约束、物理安全及终点可行性。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.relaxation_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveSimulation.lean#L153) |
| 适用限制 | 接口等价本身不产生网格单调性或保持解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-019"></a>

### ADA-019 · 罚权联合决策的真实维数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Dimension of the penalty decision space |
| 来源 | [第 6 章 · 决策维数与计算成本](Chapter6Coverage.md#dimension632) |
| 数学假设 | 正相对阶 m，有限维实物理控制空间，维数 q。 |
| 数学结论 | 两组各 m−1 个实量和一个标量使式 (6.22) 未消元的决策维数为 q+2m−1。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.penalty_finrank`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveDimension.lean#L28) |
| 适用限制 | 不计算活跃约束的秩或消元后的自由度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-020"></a>

### ADA-020 · 两类决策的维数次序

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ordering the ambient decision dimensions |
| 来源 | [第 6 章 · 决策维数与计算成本](Chapter6Coverage.md#dimension632) |
| 数学假设 | 物理输入空间相同且有限维，m 为正整数。 |
| 数学结论 | RACBF 维数较小恰当且仅当 m≥2，PACBF 维数较小恰当且仅当 m=1。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.dimension_order`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveDimension.lean#L36) |
| 适用限制 | 不保证实际求解时长的次序。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-021"></a>

### ADA-021 · 共同递增成本模型的比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Shared increasing cost model |
| 来源 | [第 6 章 · 决策维数与计算成本](Chapter6Coverage.md#dimension632) |
| 数学假设 | 两种决策空间的成本使用同一个仅依赖维数的严格递增函数。 |
| 数学结论 | 模型中 RACBF 成本较小当且仅当 m≥2。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.model_order`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveDimension.lean#L45) |
| 适用限制 | 两者各自存在多项式上界不能给出该假设。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-022"></a>

### ADA-022 · 额外计算成本的精确门槛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Break-even condition with overhead |
| 来源 | [第 6 章 · 决策维数与计算成本](Chapter6Coverage.md#dimension632) |
| 数学假设 | 共同维数成本函数与两项分别计入的附加成本。 |
| 数学结论 | RACBF 总成本较低当且仅当其附加成本之差小于维数项节省量。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.total_cost_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveDimension.lean#L52) |
| 适用限制 | 代数判据不提供具体求解器的成本估计。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-023"></a>

### ADA-023 · 混合约束的辅助输入消元

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Auxiliary elimination in the hybrid model |
| 来源 | [第 6 章 · 一阶混合模型](Chapter6Coverage.md#hybrid632) |
| 数学假设 | 一阶项目模型，指定罚权、预留量与实际物理输出速率，辅助输入自由。 |
| 数学结论 | 存在联合执行恰好要求罚权非负且合并标量行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Hybrid.project_iff`](../ILeanSafeAutonomyCBF/Adaptive/Hybrid.lean#L31) |
| 适用限制 | 仅指指定时刻，未给出整段选择。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-024"></a>

### ADA-024 · 相同系数下的混合行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hybrid row with equal coefficients |
| 来源 | [第 6 章 · 一阶混合模型](Chapter6Coverage.md#hybrid632) |
| 数学假设 | 取非负固定增益 k 并设置罚权为 k，辅助输入自由。 |
| 数学结论 | 消元后等价于物理速率加 k 倍输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Hybrid.equal_gains_iff`](../ILeanSafeAutonomyCBF/Adaptive/Hybrid.lean#L41) |
| 适用限制 | 消元后仍需实现辅助轨迹。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-025"></a>

### ADA-025 · 零预留退化为罚权行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero reserve reduction |
| 来源 | [第 6 章 · 一阶混合模型](Chapter6Coverage.md#hybrid632) |
| 数学假设 | 同时固定预留量和辅助输入为零。 |
| 数学结论 | 混合双行等价于非负罚权与一阶 PACBF 行。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Hybrid.zero_reserve_iff`](../ILeanSafeAutonomyCBF/Adaptive/Hybrid.lean#L47) |
| 适用限制 | 正预留约束下不能直接采用零预留。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-026"></a>

### ADA-026 · 自由罚权的混合行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Free multiplier in the hybrid model |
| 来源 | [第 6 章 · 一阶混合模型](Chapter6Coverage.md#hybrid632) |
| 数学假设 | 间隙非负，辅助输入和非负罚权均可选。 |
| 数学结论 | 联合可行等价于间隙严格正或物理速率加 k 倍预留量非负。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Hybrid.free_iff`](../ILeanSafeAutonomyCBF/Adaptive/Hybrid.lean#L55) |
| 适用限制 | 在零间隙处增大罚权无效。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-027"></a>

### ADA-027 · 有界罚权的混合行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Capped multiplier in the hybrid model |
| 来源 | [第 6 章 · 一阶混合模型](Chapter6Coverage.md#hybrid632) |
| 数学假设 | 非负间隙，罚权上界 M 非负，辅助输入自由。 |
| 数学结论 | 联合可行等价于取 M 后的合并行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Hybrid.capped_iff`](../ILeanSafeAutonomyCBF/Adaptive/Hybrid.lean#L63) |
| 适用限制 | 若辅助输入受限还需核验可达性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-028"></a>

### ADA-028 · 混合模型覆盖罚权模型的条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Rate inclusion for the hybrid model |
| 来源 | [第 6 章 · 一阶混合模型](Chapter6Coverage.md#hybrid632) |
| 数学假设 | 预留量介于零与物理输出之间，同一非负罚权上界 M，比较所有实数物理速率。 |
| 数学结论 | 混合模型覆盖纯罚权模型的所有可行速率当且仅当预留量为零或 M 不超过辅助增益 k。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Hybrid.capped_dominates_iff`](../ILeanSafeAutonomyCBF/Adaptive/Hybrid.lean#L74) |
| 适用限制 | 有具体输入盒时极端速率可能无法实现，必要性须重审。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-029"></a>

### ADA-029 · 混合双行的闭段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety along a hybrid execution |
| 来源 | [第 6 章 · 一阶混合模型](Chapter6Coverage.md#hybrid632) |
| 数学假设 | 非负辅助增益，双链初值合格，闭段相对导数和两条执行行同时成立。 |
| 数学结论 | 整段预留量非负且不超过物理输出，因而物理安全。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Hybrid.safe_on`](../ILeanSafeAutonomyCBF/Adaptive/Hybrid.lean#L101) |
| 适用限制 | 允许罚权无界，不直接推出严格安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-030"></a>

### ADA-030 · 混合执行的严格正性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict positivity along a hybrid execution |
| 来源 | [第 6 章 · 一阶混合模型](Chapter6Coverage.md#hybrid632) |
| 数学假设 | 满足闭段执行条件且物理初值正，若预留初值为零则补充该段罚权有上界。 |
| 数学结论 | 全段物理输出严格正。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Hybrid.positive_on`](../ILeanSafeAutonomyCBF/Adaptive/Hybrid.lean#L116) |
| 适用限制 | 给出充分条件，未证明有界性必要。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-031"></a>

### ADA-031 · 沿实际前缀传播局部条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Propagation along actual optimal prefixes |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 初态在时变状态集合内，集合中每个最优决策满足局部条件，所有执行终点仍在下一集合内。 |
| 数学结论 | 在给定时域内所有最优执行可达的非终端节点均满足该条件。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.along_of_invariant`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveExecution.lean#L74) |
| 适用限制 | 仅传播全称条件，需另证最优解与轨迹存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-032"></a>

### ADA-032 · 轨迹检查与精确端点递归的分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Execution checks and exact endpoint recursion |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 以扰动和路径为见证，端点取未按守卫筛选的执行关系的像。 |
| 数学结论 | `AllRuns` 等价于精确端点递归可行且所有实际路径均通过检查。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.penaltyRuns_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveExecution.lean#L89) |
| 适用限制 | 每个最优决策有某条执行，尚未要求每种扰动有解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-033"></a>

### ADA-033 · 逐扰动有解的鲁棒最优执行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust optimal execution with disturbance-wise existence |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 扰动类型非空，沿所有最优执行前缀检查。 |
| 数学结论 | `RobustOptimal` 等价于 `AllRuns` 与逐扰动存在解的 `Realizable` 同时成立。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.robustOptimal_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveExecution.lean#L114) |
| 适用限制 | 若执行关系漏列某些实际解，结论仅覆盖传入关系。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-034"></a>

### ADA-034 · 鲁棒最优执行推出全分支通过

| 属性 | 内容 |
| --- | --- |
| 英文名称 | All runs of a robust optimal execution |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 扰动类型非空，有限时域内满足 `RobustOptimal`。 |
| 数学结论 | 保留原决策和全部扰动轨迹对后，`AllRuns` 成立。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.RobustOptimal.allRuns`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveExecution.lean#L137) |
| 适用限制 | 反向需补充 [ADA-033](#ada-033) 的逐扰动有解条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-035"></a>

### ADA-035 · 从端点覆盖提升到鲁棒最优执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lifting endpoint coverage to robust optimal execution |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 非空扰动族，端点递归可行，每条实际分支的后继被覆盖、整段通过检查，且逐扰动有解。 |
| 数学结论 | 即使端点关系包含额外后继，也能推出实际关系上的有限步鲁棒最优执行。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.robustOptimal_of_coverage`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveExecution.lean#L143) |
| 适用限制 | 覆盖是该证明路线的充分条件。仅覆盖端点仍会漏掉段内失效，见[反例 140](Assumptions.md#pacbf-140)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-036"></a>

### ADA-036 · 从全体最优分支到已选鲁棒策略

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust execution of a selected optimal policy |
| 来源 | [第 6 章 · 执行分支与硬指令](Chapter6Coverage.md#execution) |
| 数学假设 | 鲁棒最优执行逐段检查初值与闭区间守卫，策略在实际最优前缀的非终端节点上选择最优解。 |
| 数学结论 | 该预先选择的策略满足 `Program.RobustRun`，包含每种扰动的解存在性及所有解的守卫与后继要求。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.Sampled.RobustOptimal.robustRun`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveExecution.lean#L166) |
| 适用限制 | 终点仅保证可行。一般备用可行策略应直接使用 `RobustRun`。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-037"></a>

### ADA-037 · 零斜率下消去末罚权

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Eliminating a multiplier with zero coefficient |
| 来源 | [第 6 章 · 高阶边界上的两种限制](Chapter6Coverage.md#adaptive-boundary) |
| 数学假设 | 冻结主行的末罚权系数为零，附加的末罚权集合为 $G$。 |
| 数学结论 | 指定 $u$ 可行当且仅当 $G$ 含某个非负数，并存在同一个辅助输入满足联合域和主行偏置非负。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.zero_slope_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveBoundary.lean#L29) |
| 适用限制 | 可重新选择软行松弛。零斜率没有消去辅助输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-038"></a>

### ADA-038 · 零斜率下末罚权集合的投影不变性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Invariance under admissible multiplier restrictions |
| 来源 | [第 6 章 · 高阶边界上的两种限制](Chapter6Coverage.md#adaptive-boundary) |
| 数学假设 | 末罚权系数为零，$G$ 至少含一个非负数。 |
| 数学结论 | 把末罚权限制在 $G$ 后，可行物理输入投影与自由选取非负末权时相同。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.zero_slope_eq`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveBoundary.lean#L40) |
| 适用限制 | 允许 $G$ 不含零。结论不保证最小代价或最优决策相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-039"></a>

### ADA-039 · 辅助输入上限的单调性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Monotonicity in the auxiliary input cap |
| 来源 | [第 6 章 · 高阶边界上的两种限制](Chapter6Coverage.md#adaptive-boundary) |
| 数学假设 | 同一冻结程序和末罚权集合，两个辅助输入上限满足 $M\le N$。 |
| 数学结论 | 上限 $M$ 下的每个可行物理输入在上限 $N$ 下仍然可行。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.auxCap_mono`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveBoundary.lean#L56) |
| 适用限制 | 不要求零斜率，包含关系未必严格。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-040"></a>

### ADA-040 · 辅助上下界冲突时投影为空

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Empty projection under conflicting auxiliary bounds |
| 来源 | [第 6 章 · 高阶边界上的两种限制](Chapter6Coverage.md#adaptive-boundary) |
| 数学假设 | 联合域内每个辅助输入满足 $\nu\ge L$，新增上界 $M<L$。 |
| 数学结论 | 对任意末罚权集合，受限的可行物理输入投影为空。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.auxCap_empty`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveBoundary.lean#L62) |
| 适用限制 | 只要上下界冲突即适用。反向不成立，其他行也可能不可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-041"></a>

### ADA-041 · 零斜率下辅助输入覆盖整个物理盒

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full physical projection via an unbounded auxiliary input |
| 来源 | [第 6 章 · 高阶边界上的两种限制](Chapter6Coverage.md#adaptive-boundary) |
| 数学假设 | 末罚权系数为零，联合域为 $u\in[l,h],\ \nu\ge L$，偏置为 $u-a+c\nu$，$c>0$，允许至少一个非负末权。 |
| 数学结论 | 可行物理输入恰为 $[l,h]$。可选择 $\nu=\max(L,(a-u)/c)$。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.zero_slope_full`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveBoundary.lean#L70) |
| 适用限制 | 依赖辅助输入没有额外上界。与 [ADA-003](#ada-003) 的正末权系数条件分开使用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-042"></a>

### ADA-042 · 零斜率下受限辅助输入的精确投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact projection with a capped auxiliary input |
| 来源 | [第 6 章 · 高阶边界上的两种限制](Chapter6Coverage.md#adaptive-boundary) |
| 数学假设 | 零斜率，联合域为 $u\in[l,h],\ \nu\ge L$，偏置为 $u-a+c\nu$，$c\ge0$，存在允许的非负末权，$M\ge L$。 |
| 数学结论 | 增加 $\nu\le M$ 后，投影恰为 $[\max(l,a-cM),h]$。充分性可取 $\nu=M$。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.auxCap_projection`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveBoundary.lean#L89) |
| 适用限制 | 此式允许空区间。$M<L$ 时使用 [ADA-040](#ada-040)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-043"></a>

### ADA-043 · 两投影包含方向的切换判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sharp transition between the two projection orders |
| 来源 | [第 6 章 · 高阶边界上的两种限制](Chapter6Coverage.md#adaptive-boundary) |
| 数学假设 | $A=[\max(l,a-cM),h]$，$R=[b,h]$，$l<b\le h$ 且 $c>0$。 |
| 数学结论 | 令 $T=(a-b)/c$。$A$ 真包含于 $R$、两者相等、$R$ 真包含于 $A$ 分别等价于 $M<T$、$M=T$、$T<M$。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.auxCap_compare`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveBoundary.lean#L113) |
| 适用限制 | 适用于满足上述区间表示的投影。若对照已覆盖全部物理盒，改用 [ADA-044](#ada-044)。见[反例 142](Assumptions.md#adaptive-142)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="ada-044"></a>

### ADA-044 · 受限辅助输入恢复完整物理盒的门槛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sharp cap for full physical coverage |
| 来源 | [第 6 章 · 高阶边界上的两种限制](Chapter6Coverage.md#adaptive-boundary) |
| 数学假设 | $A=[\max(l,a-cM),h]$，$l\le h$，$c>0$。 |
| 数学结论 | $A=[l,h]$ 当且仅当 $M\ge(a-l)/c$。 |
| Lean 声明 | [`SafeAutonomyCBF.AdaptiveComparison.auxCap_full_iff`](../ILeanSafeAutonomyCBF/Synthesis/AdaptiveBoundary.lean#L140) |
| 适用限制 | 以物理盒左端为比较点。与匹配较小参考区间的临界值不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="model-matching"></a>

## 未知动力学与安全输出匹配

<a id="mdl-001"></a>

### MDL-001 · 输入首次出现的阶唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of input degree |
| 来源 | [第 7.1 节 · 假设 7.1 与真实动力学（项目推论）](Chapter7Coverage.md#coordinates) |
| 数学假设 | 对同一真实场、输出与非空域有两个输入阶证书。 |
| 数学结论 | 两个阶数相等。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.HasInputDegreeOn.unique`](../ILeanSafeAutonomyCBF/Dynamics/InputDegree.lean#L53) |
| 适用限制 | 结构输入依赖按整个输入空间检验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-002"></a>

### MDL-002 · 真实输出低阶导数等于参考链

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower derivatives of the plant output |
| 来源 | [第 7.1 节 · 假设 7.1 与真实动力学（项目推论）](Chapter7Coverage.md#coordinates) |
| 数学假设 | 真实场有 $m$ 阶证书，给定解在时间集上驻域，时间集具有唯一导数，$i<m$。 |
| 数学结论 | 输出的第 $i$ 阶域内时间导数在该时间集上等于参考链第 $i$ 项沿解的值。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.HasInputDegreeOn.iteratedDerivWithin_eq`](../ILeanSafeAutonomyCBF/Dynamics/InputDegree.lean#L67) |
| 适用限制 | 仅在给定解上成立，无需假定控制可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-003"></a>

### MDL-003 · 真实输出首个含输入的导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Leading derivative along a plant solution |
| 来源 | [第 7.1 节 · 假设 7.1 与真实动力学（项目推论）](Chapter7Coverage.md#coordinates) |
| 数学假设 | 给定 $m$ 阶证书及驻域解，时间集具有唯一导数，所取时刻属于该集。 |
| 数学结论 | 第 $m$ 阶导数等于参考链第 $m-1$ 项沿实际输入对应速度的方向导数。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.HasInputDegreeOn.iteratedDerivWithin_leading`](../ILeanSafeAutonomyCBF/Dynamics/InputDegree.lean#L84) |
| 适用限制 | 未要求这一输入使该导数非零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-004"></a>

### MDL-004 · 仿射参考链化为漂移链

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine reference chain equals drift iterates |
| 来源 | [第 7.1 节 · 假设 7.1 与真实动力学（项目推论）](Chapter7Coverage.md#coordinates) |
| 数学假设 | 取控制仿射场、实值输出和任意自然数阶。 |
| 数学结论 | 零输入参考链逐项等于漂移 Lie 导数迭代。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.chain_field`](../ILeanSafeAutonomyCBF/Dynamics/InputDegree.lean#L106) |
| 适用限制 | 函数恒等式。用作时间导数仍需可微性与解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-005"></a>

### MDL-005 · 仿射场上的两种相对阶证书等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Input degree agrees with affine relative degree |
| 来源 | [第 7.1 节 · 假设 7.1 与真实动力学（项目推论）](Chapter7Coverage.md#coordinates) |
| 数学假设 | 真实场为控制仿射场，固定输出、域和阶数。 |
| 数学结论 | 一般输入阶证书等价于定义 3.1 的结构相对阶证书。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.hasInputDegreeOn_field_iff`](../ILeanSafeAutonomyCBF/Dynamics/InputDegree.lean#L121) |
| 适用限制 | 两个证书都在环境输入空间中比较控制作用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-006"></a>

### MDL-006 · 固定坐标系的已知阶数表唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of a coordinate degree table |
| 来源 | [第 7.1 节 · 假设 7.1 与真实动力学（项目推论）](Chapter7Coverage.md#coordinates) |
| 数学假设 | 同一真实场、完整坐标系和域满足两份假设 7.1 证书。 |
| 数学结论 | 两个给定的阶数函数逐项相等。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.KnownCoordinateDegrees.unique`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L37) |
| 适用限制 | 唯一性不提供从观测估计阶数的算法。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-007"></a>

### MDL-007 · 从坐标表取出安全输出证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Matching for a coordinate output |
| 来源 | [第 7.1 节 · 安全函数同阶判据（项目推论）](Chapter7Coverage.md#matching) |
| 数学假设 | 给定真实场及模型的坐标匹配证书，选择一个坐标。 |
| 数学结论 | 该坐标作为输出时，两侧共同相对阶等于表中对应项。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.CoordinatesMatch.output`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L56) |
| 适用限制 | 一般组合输出须另验，见[反例 145](Assumptions.md#coordinate-145)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-008"></a>

### MDL-008 · 安全输出同阶的模型输入行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact model row test for a known output degree |
| 来源 | [第 7.1 节 · 安全函数同阶判据（项目推论）](Chapter7Coverage.md#matching) |
| 数学假设 | 已知真实输出为 $m$ 阶，模型域非空，模型前 $m$ 个漂移迭代项（从零阶起）逐点可微。 |
| 数学结论 | 同阶当且仅当模型各点的前 $m$ 个输入行中恰有第 $m$ 行非零。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.matches_iff_rows`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L62) |
| 适用限制 | 真实域和模型域可以不同，需给出指定安全输出本身的真实阶数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-009"></a>

### MDL-009 · 按速度集合迁移输出相对阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Degree transfer by equality of velocity ranges |
| 来源 | [第 7.1 节 · 安全函数同阶判据（项目推论）](Chapter7Coverage.md#matching) |
| 数学假设 | 真实输出已有阶证书，零输入速度场在全空间相等，两侧速度集合在共同域逐点相等。 |
| 数学结论 | 模型对同一输出有相同阶数。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.of_velocity_range`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L81) |
| 适用限制 | 充分条件。速度集合遍历全部输入，两侧实现某个速度的控制可不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-010"></a>

### MDL-010 · 相同漂移和输入像保证同阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equal drifts and input images preserve degree |
| 来源 | [第 7.1 节 · 安全函数同阶判据（项目推论）](Chapter7Coverage.md#matching) |
| 数学假设 | 两个仿射系统漂移函数相等，增益的像在共同域逐点相等，真实侧已知输出阶数。 |
| 数学结论 | 模型继承该阶数，得到双侧匹配证书。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.of_same_drift`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L112) |
| 适用限制 | 不保证受限输入下的可达速度集合相等或输入增益同号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-011"></a>

### MDL-011 · 共同输入下真实输出与模型输出的高阶导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint leading derivatives under one input signal |
| 来源 | [第 7.1 节 · 式 (7.1) 与共同输入（项目推论）](Chapter7Coverage.md#joint) |
| 数学假设 | 同阶输出证书、同一合法输入下的两条给定解、各自驻域、时间集具有唯一导数，时刻在集内。 |
| 数学结论 | 真实输出和模型输出的第 $m$ 阶导数分别由真实速率及模型仿射表达式给出。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.MatchesOutput.leading_on`](../ILeanSafeAutonomyCBF/Dynamics/ModelMatching.lean#L141) |
| 适用限制 | 两式使用同一时刻的输入，导数值可不同，参见[独立下游](LibraryUsage.md#model-matching)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="boundary-transfer"></a>

## 第 7.1 节 · 受限输入下的边界可行性迁移

<a id="mdl-012"></a>

### MDL-012 · 受限速度像包含推出输出速率像包含

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restricted velocity inclusion implies rate inclusion |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 在共同状态 $z$，模型在 $S$ 上的速度像包含于真实场在 $T$ 上的速度像。 |
| 数学结论 | 对同一输出 $b$，模型速率像包含于真实速率像。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.rateSet_subset_of_velocity_subset`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L44) |
| 适用限制 | 两侧使用同一线性泛函 $Db(z)$。解释为实际导数时需可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-013"></a>

### MDL-013 · 输出速率逐值支配下的可行性迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Boundary feasibility from attainable rate domination |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 对模型每个可达速率，真实侧都可达到不小于它的速率，且模型有边界可行输入。 |
| 数学结论 | 真实侧存在满足非负速率约束的允许输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.boundary_nonempty_of_rate_dominance`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L52) |
| 适用限制 | 两侧可在不同状态求值，见证输入可以不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-014"></a>

### MDL-014 · 受限速度像包含下的可行性迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Boundary feasibility by restricted velocity inclusion |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 在同一状态，模型受限速度像包含于真实受限速度像，模型有边界可行输入。 |
| 数学结论 | 真实侧存在边界可行输入。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.boundary_nonempty_of_velocity_subset`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L60) |
| 适用限制 | 区别于 [MDL-009](#mdl-009) 的环境空间。即使两像相同，[可行指令也可不相交](../Tests/BoundaryTransfer.lean#L40)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-015"></a>

### MDL-015 · 上确界与零速率的精确可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact boundary test by supremum and zero attainment |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 允许输入集非空，输出速率像在实数中有上界。 |
| 数学结论 | 边界可行当且仅当速率上确界严格为正，或存在实际可达的零速率。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.boundary_nonempty_iff_sup`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L67) |
| 适用限制 | 仅有上确界非负不够，见[缺失端点测试](../Tests/BoundaryTransfer.lean#L63)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-016"></a>

### MDL-016 · 最大输出速率的精确可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Boundary feasibility by a greatest rate |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 给定受限速率像的最大元 $m$，含达到该值的见证。 |
| 数学结论 | 边界可行当且仅当 $0\le m$。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.boundary_nonempty_iff_max`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L84) |
| 适用限制 | 不需要紧性，但最大元必须属于该像。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-017"></a>

### MDL-017 · 紧输入集上的最大输出速率

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attained maximum rate on compact inputs |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 允许输入集非空紧，固定状态处真实场对输入在该集合上连续。 |
| 数学结论 | 受限输出速率像以其实数上确界为最大元。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.rateSet_isGreatest`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L95) |
| 适用限制 | 无须假设输入仿射或输入集凸。仍需检验最大值的符号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-018"></a>

### MDL-018 · 紧集上的上确界比较与可行性迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Boundary transfer by comparing suprema with compact plant inputs |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 真实允许集非空紧，真实速度关于输入连续。模型速率有上界，上确界不超过真实侧，模型有可行输入。 |
| 数学结论 | 真实侧有可行输入，即使模型上确界不取到。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.boundary_nonempty_of_compact`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L104) |
| 适用限制 | 结论允许改选输入。见[速度像不包含的正例](../Tests/BoundaryTransfer.lean#L84)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-019"></a>

### MDL-019 · 同一指令通过边界检验的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact test for reuse of all boundary commands |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 模型与真实侧输入类型相同，允许集和评价状态可不同。 |
| 数学结论 | 模型边界输入集包含于真实边界输入集，当且仅当每条模型通过的指令在真实侧合法且速率非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.boundaryInputs_subset_iff`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L119) |
| 适用限制 | 若模型集合为空，包含关系仍成立。实际选取须另证非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-020"></a>

### MDL-020 · 同一指令的输出速率比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reuse by pointwise comparison on accepted commands |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 模型允许集包含于真实允许集，且在通过模型检验的每条指令上，真实速率不小于模型速率。 |
| 数学结论 | 每条模型边界可行指令在真实侧也可直接使用。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.boundaryInputs_subset_of_rate`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L125) |
| 适用限制 | 只给充分条件，无需比较模型拒绝的输入。见[保守模型](LibraryUsage.md#boundary-transfer)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-021"></a>

### MDL-021 · 速度误差预算下的单指令边界保证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A command margin for bounded velocity mismatch |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 同一状态与指令，真实侧允许该指令，速度差范数至多 $\varepsilon$，模型速率至少为输出微分的算子范数乘 $\varepsilon$。 |
| 数学结论 | 该指令属于真实边界输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.mem_boundaryInputs_of_margin`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L132) |
| 适用限制 | 须给出该指令的实际失配界。[等号测试](../Tests/BoundaryTransfer.lean#L109)允许真实速率为零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="mdl-022"></a>

### MDL-022 · 共同输入下沿解非负导数的迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative derivative transfer along a joint run |
| 来源 | [第 7.1 节 · 受限输入与边界可行性（项目推论）](Chapter7Coverage.md#boundary-transfer) |
| 数学假设 | 给定式 (7.1) 的共同执行。在所考察时刻相对时间集的导数唯一，输出在两状态可微，模型边界输入集包含于真实侧，模型沿解导数非负。 |
| 数学结论 | 真实输出在该时刻沿解的集合内导数非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.IsJointRunOn.boundary_deriv`](../ILeanSafeAutonomyCBF/Dynamics/BoundaryTransfer.lean#L144) |
| 适用限制 | 两条解已给定。单点结论不保证后续前向不变性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="event-driven"></a>

## 第 7.2.1 节 · 误差、触发时刻与模型重置

<a id="evt-001"></a>

### EVT-001 · 从模型与误差重建真实状态

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Plant state reconstruction |
| 来源 | [第 7.2.1 节 · 式 (7.2)–(7.6) · 轨迹误差与 CBF 展开（项目推论）](Chapter7Coverage.md#error721) |
| 数学假设 | 任意真实轨迹、模型轨迹及同一时刻。 |
| 数学结论 | 模型状态与真实减模型的误差之和等于真实状态。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.add_stateError`](../ILeanSafeAutonomyCBF/EventDriven/Error.lean#L30) |
| 适用限制 | 纯代数关系，不涉及误差大小。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-002"></a>

### EVT-002 · 重建输出的链式法则

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Chain rule for the reconstructed output |
| 来源 | [第 7.2.1 节 · 式 (7.2)–(7.6) · 轨迹误差与 CBF 展开（项目推论）](Chapter7Coverage.md#error721) |
| 数学假设 | 模型和误差在同一时间集内有导数，输出在两状态之和处可微。 |
| 数学结论 | 输出导数等于同一微分分别作用于模型速度和误差速度所得两项之和。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.hasDerivWithinAt_reconstructed`](../ILeanSafeAutonomyCBF/EventDriven/Error.lean#L35) |
| 适用限制 | 不要求模型与误差相互独立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-003"></a>

### EVT-003 · 状态误差在给定段内的导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Within-derivative of state error |
| 来源 | [第 7.2.1 节 · 式 (7.2)–(7.6) · 轨迹误差与 CBF 展开（项目推论）](Chapter7Coverage.md#error721) |
| 数学假设 | 给定共同输入的两条解，时刻属于该段。 |
| 数学结论 | 误差的段内导数为真实速度减模型速度。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.hasDerivWithinAt_stateError`](../ILeanSafeAutonomyCBF/EventDriven/Error.lean#L51) |
| 适用限制 | 不跨越模型重置点取双侧导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-004"></a>

### EVT-004 · 唯一导数下的速度差公式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Velocity difference on a unique derivative domain |
| 来源 | [第 7.2.1 节 · 式 (7.2)–(7.6) · 轨迹误差与 CBF 展开（项目推论）](Chapter7Coverage.md#error721) |
| 数学假设 | 给定共同执行，时间集具有唯一导数且含所取时刻。 |
| 数学结论 | 误差的域内导数等于两侧在实际输入下的速差。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.derivWithin_stateError`](../ILeanSafeAutonomyCBF/EventDriven/Error.lean#L56) |
| 适用限制 | 两个速度在各自状态处计算。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-005"></a>

### EVT-005 · 使用实际速差时的四项恒等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Four-term identity with actual velocity error |
| 来源 | [第 7.2.1 节 · 式 (7.2)–(7.6) · 轨迹误差与 CBF 展开（项目推论）](Chapter7Coverage.md#error721) |
| 数学假设 | 使用真实减模型的状态差、同一输入与相应速差。 |
| 数学结论 | 式 (7.6) 四项之和等于真实场的输出速率加增益项。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.modelCBFValue_errorRate`](../ILeanSafeAutonomyCBF/EventDriven/Error.lean#L70) |
| 适用限制 | 微分算子的代数恒等式，解释为轨迹导数另需可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-006"></a>

### EVT-006 · 沿解的一阶 CBF 不等式等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equivalence of the two CBF inequalities along solutions |
| 来源 | [第 7.2.1 节 · 式 (7.2)–(7.6) · 轨迹误差与 CBF 展开（项目推论）](Chapter7Coverage.md#error721) |
| 数学假设 | 给定共同执行及唯一导数时间集，输出在所取时刻的真实状态可微。 |
| 数学结论 | 式 (7.5) 与使用实际误差和段内导数的式 (7.6) 逐点等价。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.cbf_iff_modelCBFValue`](../ILeanSafeAutonomyCBF/EventDriven/Error.lean#L78) |
| 适用限制 | 不允许删去误差导数项，未证明闭环安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-007"></a>

### EVT-007 · 首次触发时刻唯一

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness of the first occurrence |
| 来源 | [第 7.2.1 节 · 式 (7.18) · 首次触界（项目推论）](Chapter7Coverage.md#trigger721) |
| 数学假设 | 同一谓词、相同起点，两个时刻均为严格晚于起点的首次出现。 |
| 数学结论 | 两个时刻相等。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FirstAfter.unique`](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L29) |
| 适用限制 | 不保证事件存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-008"></a>

### EVT-008 · 严格内点不触界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict membership excludes contact |
| 来源 | [第 7.2.1 节 · 式 (7.18) · 首次触界（项目推论）](Chapter7Coverage.md#trigger721) |
| 数学假设 | 三组监测量在该时刻逐分量严格小于阈值。 |
| 数学结论 | 该时刻没有分量触界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.Inside.not_hit`](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L74) |
| 适用限制 | 单点结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-009"></a>

### EVT-009 · 整组触界蕴含分量触界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vector equality implies a component contact |
| 来源 | [第 7.2.1 节 · 式 (7.18) · 首次触界（项目推论）](Chapter7Coverage.md#trigger721) |
| 数学假设 | 坐标族非空，某一组的所有分量同时触界。 |
| 数学结论 | 至少一个分量触界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.VectorHit.hit`](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L81) |
| 适用限制 | 逆向不成立，见[反例 146](Assumptions.md#vector-trigger-146)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-010"></a>

### EVT-010 · 无较早触界推出闭界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed bounds without earlier contact |
| 来源 | [第 7.2.1 节 · 式 (7.18) · 首次触界（项目推论）](Chapter7Coverage.md#trigger721) |
| 数学假设 | 闭段内各分量连续，起点严格在界内，开段内无分量触界。 |
| 数学结论 | 全闭段满足三组非严格界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.within_of_no_earlier`](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L95) |
| 适用限制 | 不要求末端实际触发或坐标数有限。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-011"></a>

### EVT-011 · 首次触界前后端点的误差界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict and closed bounds up to first contact |
| 来源 | [第 7.2.1 节 · 式 (7.18) · 首次触界（项目推论）](Chapter7Coverage.md#trigger721) |
| 数学假设 | 从严格内点起步，监测量在闭段内逐分量连续，终点是首次触界。 |
| 数学结论 | 左闭右开段上严格满足界，闭段上满足非严格界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.bounds_until_first`](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L111) |
| 适用限制 | 终点采用重置前的旧段数据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-012"></a>

### EVT-012 · 首次触界与首次不再严格在界内等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First boundary contact and first loss of strictness |
| 来源 | [第 7.2.1 节 · 式 (7.18) · 首次触界（项目推论）](Chapter7Coverage.md#trigger721) |
| 数学假设 | 闭段内逐分量连续，起点严格在界内。 |
| 数学结论 | 终点首次有分量触界，当且仅当它是首次不满足严格界的时刻。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.first_iff`](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L123) |
| 适用限制 | 相切也会触发，不要求穿越。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-013"></a>

### EVT-013 · 无触界的有限保持段

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict bounds on a contact-free interval |
| 来源 | [第 7.2.1 节 · 式 (7.18) · 首次触界（项目推论）](Chapter7Coverage.md#trigger721) |
| 数学假设 | 闭段内逐分量连续，起点严格在界内，直至终点均无后继触界。 |
| 数学结论 | 含终点在内的整段均在严格界内。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.inside_of_no_hit`](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L138) |
| 适用限制 | 只涉及给定时域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-014"></a>

### EVT-014 · 有限坐标下首次触界存在

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a first contact for finite monitors |
| 来源 | [第 7.2.1 节 · 式 (7.18) · 首次触界（项目推论）](Chapter7Coverage.md#trigger721) |
| 数学假设 | 坐标有限，闭段内逐分量连续，起点严格在界内，段内存在晚于起点的触界。 |
| 数学结论 | 存在不晚于终点的首次触界时刻。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.exists_first`](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L158) |
| 适用限制 | 利用有限个闭触界集合在紧时间段上的并。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-015"></a>

### EVT-015 · 唯一首次触界或永久保持严格界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique first contact or strict bounds forever |
| 来源 | [第 7.2.1 节 · 式 (7.18) · 首次触界（项目推论）](Chapter7Coverage.md#trigger721) |
| 数学假设 | 有限坐标，监测轨迹在起点以后的整个闭半轴连续，初始严格在界内。 |
| 数学结论 | 存在唯一首次触界，或对所有未来时刻保持严格界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.first_or_forever`](../ILeanSafeAutonomyCBF/EventDriven/Trigger.lean#L177) |
| 适用限制 | 预设一条全未来轨迹，不保证解延拓或排除多段事件聚积。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-016"></a>

### EVT-016 · 常量平移实现漂移更新

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Realizing a reset by constant drift translation |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) · 重置与新输入（项目推论）](Chapter7Coverage.md#reset721) |
| 数学假设 | 给定旧模型、真实状态、旧模型状态及修正向量。 |
| 数学结论 | 平移漂移函数并同步状态可满足两条重置等式。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.shiftDrift_reset`](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L41) |
| 适用限制 | 只是点值处方的一种实现，保留输入集和增益函数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-017"></a>

### EVT-017 · 同步后状态误差为零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero state error after synchronization |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) · 重置与新输入（项目推论）](Chapter7Coverage.md#reset721) |
| 数学假设 | 一次模型重置满足状态同步和漂移更新。 |
| 数学结论 | 新模型状态与真实状态之差为零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.zero_error`](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L60) |
| 适用限制 | 不约束误差导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-018"></a>

### EVT-018 · 切换后速差的精确分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact post-switch rate residual |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) · 重置与新输入（项目推论）](Chapter7Coverage.md#reset721) |
| 数学假设 | 给定一次重置、真实场及前后两条输入。 |
| 数学结论 | 新速差等于旧速差扣除修正量，再加两侧输入贡献的变化差。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.residual`](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L65) |
| 适用限制 | 使用各自段内的速度，未假定两条输入相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-019"></a>

### EVT-019 · 累加修正的历史余项

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Residual of the cumulative update |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) · 重置与新输入（项目推论）](Chapter7Coverage.md#reset721) |
| 数学假设 | 将所有样本之和加在旧漂移上，当前样本等于旧速差。 |
| 数学结论 | 新速差为切换差额减去当前以前的样本之和。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.residual_sum`](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L73) |
| 适用限制 | 和从索引零开始，需明确第零个样本。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-020"></a>

### EVT-020 · 新速差严格达标的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact correction intervals for strict rate bounds |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) · 重置与新输入（项目推论）](Chapter7Coverage.md#reset721) |
| 数学假设 | 已重置，给定坐标、阈值和实际选取的前后输入。 |
| 数学结论 | 新速差逐分量严格达标，当且仅当修正量逐分量落在以旧速差加切换差额为中心的开区间。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.strict_iff`](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L81) |
| 适用限制 | 须用新输入校核。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-021"></a>

### EVT-021 · 新输入已知时的速差充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sufficient rate margin for a selected command |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) · 重置与新输入（项目推论）](Chapter7Coverage.md#reset721) |
| 数学假设 | 旧速差扣除修正后的绝对值与切换差额绝对值之和逐分量严格小于阈值。 |
| 数学结论 | 重置后速差满足严格界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.strict_of_budget`](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L93) |
| 适用限制 | 未利用两项抵消，是充分条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-022"></a>

### EVT-022 · 求解前对全部新输入预留裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform margin for all admissible next commands |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) · 重置与新输入（项目推论）](Chapter7Coverage.md#reset721) |
| 数学假设 | 所有允许新输入的切换差额有统一分量界，与修正后旧速差的绝对值相加仍严格小于阈值。 |
| 数学结论 | 每个允许的新输入均使重置后的速差严格达标。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.strict_for_inputs`](../ILeanSafeAutonomyCBF/EventDriven/Reset.lean#L103) |
| 适用限制 | 未证明允许输入集非空或 QP 可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-023"></a>

### EVT-023 · 模型状态盒的位移判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Displacement characterization of the model box |
| 来源 | [第 7.2.1 节 · 式 (7.9)–(7.11) 与算法 1 · 单段执行（项目推论）](Chapter7Coverage.md#hold721) |
| 数学假设 | 给定线性坐标、状态域、中心及半径。 |
| 数学结论 | 属于模型盒当且仅当属于状态域且各位移分量的绝对值不超过半径。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.mem_modelBox_iff`](../ILeanSafeAutonomyCBF/EventDriven/Hold.lean#L33) |
| 适用限制 | 位移界单独不能保证模型驻域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-024"></a>

### EVT-024 · 实际保持段的监测量连续性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of the observed traces on a hold |
| 来源 | [第 7.2.1 节 · 式 (7.9)–(7.11) 与算法 1 · 单段执行（项目推论）](Chapter7Coverage.md#hold721) |
| 数学假设 | 固定输入下给定共同解，真实速度沿该段连续。 |
| 数学结论 | 误差、速差与模型位移的各坐标在该段连续。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.regular_observe`](../ILeanSafeAutonomyCBF/EventDriven/Hold.lean#L54) |
| 适用限制 | 未假设未知场全局连续，不跨越重置。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-025"></a>

### EVT-025 · 重置后严格起步的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict initialization after a reset |
| 来源 | [第 7.2.1 节 · 式 (7.9)–(7.11) 与算法 1 · 单段执行（项目推论）](Chapter7Coverage.md#hold721) |
| 数学假设 | 给定重置，状态误差和模型位移的半径均严格为正。 |
| 数学结论 | 三组监测量初值严格达标当且仅当新输入下速差逐分量严格达标。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.inside_reset_iff`](../ILeanSafeAutonomyCBF/EventDriven/Hold.lean#L68) |
| 适用限制 | 只判定起点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-026"></a>

### EVT-026 · 闭界与实测导数及模型盒等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Observed bounds in terms of actual derivatives |
| 来源 | [第 7.2.1 节 · 式 (7.9)–(7.11) 与算法 1 · 单段执行（项目推论）](Chapter7Coverage.md#hold721) |
| 数学假设 | 给定共同保持段、唯一导数时间集和域内模型状态。 |
| 数学结论 | 闭界恰好是状态误差界、实际误差导数界及模型盒成员关系。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.within_observe_iff`](../ILeanSafeAutonomyCBF/EventDriven/Hold.lean#L84) |
| 适用限制 | 使用同一保持输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-027"></a>

### EVT-027 · 重置至首次触界的实际误差界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Actual error bounds from reset to first contact |
| 来源 | [第 7.2.1 节 · 式 (7.9)–(7.11) 与算法 1 · 单段执行（项目推论）](Chapter7Coverage.md#hold721) |
| 数学假设 | 重置及速差裕量通过检查，状态和位移半径为正。给定共同保持解、连续真实速度、模型驻域与首次触界终点。 |
| 数学结论 | 从重置后直到下一次重置前的闭段，在所选坐标上满足式 (7.9)–(7.11)，包括实际误差导数界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.bounds_after_reset`](../ILeanSafeAutonomyCBF/EventDriven/Hold.lean#L94) |
| 适用限制 | 全状态结论需完整坐标族。未推导安全性、QP 可行性或多段时间覆盖。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="robust-hold"></a>

## 第 7.2.1 节 · 鲁棒约束与单保持区间安全

<a id="evt-028"></a>

### EVT-028 · 扩展极值域的投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection of the extended search domain |
| 来源 | [第 7.2.1 节 · 式 (7.12)–(7.15)（项目推论）](Chapter7Coverage.md#extrema721) |
| 数学假设 | 各速差半径非负。 |
| 数学结论 | 存在容许速差的模型状态与误差对，恰为模型盒、误差盒与重构安全约束的交集。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Cell.project_iff`](../ILeanSafeAutonomyCBF/EventDriven/Extrema.lean#L21) |
| 适用限制 | 只消去独立速差，不证明实际轨迹在域内。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-029"></a>

### EVT-029 · 安全重置给出非空搜索域

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonempty search domain after a safe reset |
| 来源 | [第 7.2.1 节 · 式 (7.12)–(7.15)（项目推论）](Chapter7Coverage.md#extrema721) |
| 数学假设 | 中心在环境域内且安全，三组半径非负。 |
| 数学结论 | 中心配零误差和零速差给出搜索点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Cell.points_nonempty`](../ILeanSafeAutonomyCBF/EventDriven/Extrema.lean#L29) |
| 适用限制 | 该点不必由实际保持输入实现。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-030"></a>

### EVT-030 · 全坐标下安全搜索域的紧性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compact safe domain in full coordinates |
| 来源 | [第 7.2.1 节 · 式 (7.12)–(7.15)（项目推论）](Chapter7Coverage.md#extrema721) |
| 数学假设 | 有限坐标构成连续线性等价，环境域闭，输出连续。 |
| 数学结论 | 模型盒、两种误差盒和重构安全约束的交集紧。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Cell.points_compact`](../ILeanSafeAutonomyCBF/EventDriven/Extrema.lean#L41) |
| 适用限制 | 不要求环境域本身有界，不自动保证非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-031"></a>

### EVT-031 · 分项极值与联合极小值存在

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment of separate and joint extrema |
| 来源 | [第 7.2.1 节 · 式 (7.12)–(7.15)（项目推论）](Chapter7Coverage.md#extrema721) |
| 数学假设 | 搜索域非空且紧，输出为一阶连续可微，比较函数在非负半轴连续，模型为库内控制仿射系统。 |
| 数学结论 | 同时存在四类分项界和备注 7.1 的联合最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Exact.exists_with_joint`](../ILeanSafeAutonomyCBF/EventDriven/Extrema.lean#L65) |
| 适用限制 | 不要求所有极值在同一点达到，也未提供数值算法。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-032"></a>

### EVT-032 · 零输入的最坏乘积

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Worst product at zero input |
| 来源 | [第 7.2.1 节 · 式 (7.15)–(7.16)（项目推论）](Chapter7Coverage.md#sign721) |
| 数学假设 | 给定两个实端点。 |
| 数学结论 | 零输入下分量贡献为零。 |
| Lean 声明 | [`SafeAutonomyCBF.Robust.signedTerm_zero`](../ILeanSafeAutonomyCBF/Robust/Bounds.lean#L23) |
| 适用限制 | 不决定其他通道的符号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-033"></a>

### EVT-033 · 按输入符号取端点的下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Endpoint lower bound by input sign |
| 来源 | [第 7.2.1 节 · 式 (7.15)–(7.16)（项目推论）](Chapter7Coverage.md#sign721) |
| 数学假设 | 真实系数位于两个端点之间。 |
| 数学结论 | 非负输入取下端点，负输入取上端点，所得乘积不超过实际乘积。 |
| Lean 声明 | [`SafeAutonomyCBF.Robust.signedTerm_le`](../ILeanSafeAutonomyCBF/Robust/Bounds.lean#L27) |
| 适用限制 | 允许系数变号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-034"></a>

### EVT-034 · 符号分支等于两端乘积的最小值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Minimum of the two endpoint products |
| 来源 | [第 7.2.1 节 · 式 (7.15)–(7.16)（项目推论）](Chapter7Coverage.md#sign721) |
| 数学假设 | 下端点不大于上端点。 |
| 数学结论 | 符号分支等于两个端点乘积的较小者。 |
| Lean 声明 | [`SafeAutonomyCBF.Robust.signedTerm_eq_min`](../ILeanSafeAutonomyCBF/Robust/Bounds.lean#L35) |
| 适用限制 | 端点相同或输入为零时允许并列。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-035"></a>

### EVT-035 · 多输入行逐项下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Componentwise lower bound on a finite input row |
| 来源 | [第 7.2.1 节 · 式 (7.15)–(7.16)（项目推论）](Chapter7Coverage.md#sign721) |
| 数学假设 | 标量常数与有限个系数各有有效界。 |
| 数学结论 | 鲁棒行不超过给定实际行。 |
| Lean 声明 | [`SafeAutonomyCBF.Robust.robustRow_le`](../ILeanSafeAutonomyCBF/Robust/Bounds.lean#L50) |
| 适用限制 | 各项最坏值未必共同实现。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-036"></a>

### EVT-036 · 鲁棒行的线性提升等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Linear lift of a robust row |
| 来源 | [第 7.2.1 节 · 式 (7.15)–(7.16)（项目推论）](Chapter7Coverage.md#sign721) |
| 数学假设 | 有限输入族的各对端点有序。 |
| 数学结论 | 行非负当且仅当存在同时受两端乘积上界约束、总和达标的辅助变量。 |
| Lean 声明 | [`SafeAutonomyCBF.Robust.robustRow_nonneg_iff`](../ILeanSafeAutonomyCBF/Robust/Bounds.lean#L62) |
| 适用限制 | 两端固定时才是输入和辅助量的线性不等式。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-037"></a>

### EVT-037 · 独立系数盒上的全称判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Universal criterion on a coefficient box |
| 来源 | [第 7.2.1 节 · 式 (7.15)–(7.16)（项目推论）](Chapter7Coverage.md#sign721) |
| 数学假设 | 有限个有序区间组成直积。 |
| 数学结论 | 鲁棒行非负等价于任取盒中系数时原行均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Robust.robustRow_nonneg_iff_forall`](../ILeanSafeAutonomyCBF/Robust/Bounds.lean#L75) |
| 适用限制 | 对耦合系数的可达子集通常只有充分性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-038"></a>

### EVT-038 · 精确列界的顺序

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ordering of exact column bounds |
| 来源 | [第 7.2.1 节 · 式 (7.16) 与备注 7.1（项目推论）](Chapter7Coverage.md#row721) |
| 数学假设 | 给定同一搜索域上的完整精确极值证书 `Exact`。 |
| 数学结论 | 每列下界均不大于上界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Exact.ordered`](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean#L30) |
| 适用限制 | 不要求列系数恒号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-039"></a>

### EVT-039 · 分项极值给出有效证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Certificate from separate minima |
| 来源 | [第 7.2.1 节 · 式 (7.16) 与备注 7.1（项目推论）](Chapter7Coverage.md#row721) |
| 数学假设 | 四类极值符合原搜索域。 |
| 数学结论 | 前三项下界之和与列端点组成有效的逐点证书。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Exact.separate`](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean#L34) |
| 适用限制 | 未断言分项和达到联合最小值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-040"></a>

### EVT-040 · 联合极值给出有效证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Certificate from a joint minimum |
| 来源 | [第 7.2.1 节 · 式 (7.16) 与备注 7.1（项目推论）](Chapter7Coverage.md#row721) |
| 数学假设 | 给定完整的 `Exact` 证书及同域上前三项之和的最小值。 |
| 数学结论 | 以联合值替换分项和仍给出有效证书。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Exact.joint`](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean#L42) |
| 适用限制 | 保留逐列极值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-041"></a>

### EVT-041 · 分项最小值之和不超过联合最小值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sum of minima versus minimum of a sum |
| 来源 | [第 7.2.1 节 · 式 (7.16) 与备注 7.1（项目推论）](Chapter7Coverage.md#row721) |
| 数学假设 | 给定完整的 `Exact` 证书，分项与联合极值在同一域取得。 |
| 数学结论 | 联合下界至少与分项下界一样大。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Exact.sum_le_joint`](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean#L47) |
| 适用限制 | 允许相等。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-042"></a>

### EVT-042 · 联合与分项界相等的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common minimizer criterion |
| 来源 | [第 7.2.1 节 · 式 (7.16) 与备注 7.1（项目推论）](Chapter7Coverage.md#row721) |
| 数学假设 | 给定完整的 `Exact` 证书与同域的联合最小值。 |
| 数学结论 | 两界相等当且仅当漂移、比较项和速差贡献有共同极小点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Exact.sum_eq_joint_iff`](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean#L53) |
| 适用限制 | 不涉及输入列的极值点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-043"></a>

### EVT-043 · 合并最小化不缩小可行输入集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Dominance of the joint robust row |
| 来源 | [第 7.2.1 节 · 式 (7.16) 与备注 7.1（项目推论）](Chapter7Coverage.md#row721) |
| 数学假设 | 给定完整的 `Exact` 证书与同域的联合最小值，对同一有限控制向量比较两行。 |
| 数学结论 | 分项行逐点不超过合并行，故原可行输入均保留。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Exact.row_le_joint`](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean#L73) |
| 适用限制 | 不能据此推出严格扩大。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-044"></a>

### EVT-044 · 模型约束的方向展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Coordinate expansion of the model constraint |
| 来源 | [第 7.2.1 节 · 式 (7.16) 与备注 7.1（项目推论）](Chapter7Coverage.md#row721) |
| 数学假设 | 实际命令为有限方向线性组合。 |
| 数学结论 | 式 (7.6) 等于三项之和加各输入列乘积之和。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Cell.expand`](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean#L79) |
| 适用限制 | 不要求方向张成整个输入空间。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-045"></a>

### EVT-045 · 搜索域上鲁棒行控制真实表达式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust lower bound on the search domain |
| 来源 | [第 7.2.1 节 · 式 (7.16) 与备注 7.1（项目推论）](Chapter7Coverage.md#row721) |
| 数学假设 | 给定逐点证书和属于搜索域的三元组。 |
| 数学结论 | 鲁棒行不超过式 (7.6) 左端。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Bound.row_le`](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean#L89) |
| 适用限制 | 搜索域已经包含安全条件，不能单独推出不变性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-046"></a>

### EVT-046 · 速差严格在盒内时的严格下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict row bound at an interior velocity error |
| 来源 | [第 7.2.1 节 · 式 (7.16) 与备注 7.1（项目推论）](Chapter7Coverage.md#row721) |
| 数学假设 | 在搜索域内，有限个速差分量严格达标，输出微分非零，证书覆盖整个闭速差盒。 |
| 数学结论 | 鲁棒行严格小于该点式 (7.6) 的左端。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Bound.row_lt`](../ILeanSafeAutonomyCBF/EventDriven/RobustRow.lean#L97) |
| 适用限制 | 只在速差内点使用，未要求鲁棒行严格为正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-047"></a>

### EVT-047 · 由零点严格内指推出闭段非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed interval safety by strict inward derivatives |
| 来源 | [第 7.2.1 节 · 定理 7.1 的边界论证（项目推论）](Chapter7Coverage.md#boundary721) |
| 数学假设 | 实值轨迹在闭段连续，起点非负，半开段内每个零点有严格正的段内导数。 |
| 数学结论 | 整条闭段非负，含右端点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.nonneg_of_strict_boundary`](../ILeanSafeAutonomyCBF/EventDriven/StrictBoundary.lean#L26) |
| 适用限制 | 只要求零点导数，不把非严格条件代入此结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-048"></a>

### EVT-048 · 非零线性泛函在盒内部严格高于下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict lower bound for a nonzero functional in a box |
| 来源 | [第 7.2.1 节 · 定理 7.1 的边界论证（项目推论）](Chapter7Coverage.md#boundary721) |
| 数学假设 | 有限个连续线性测量定义闭盒，泛函非零，点严格在盒内。 |
| 数学结论 | 该点函数值严格大于任一全盒下界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.strict_of_box_lower_bound`](../ILeanSafeAutonomyCBF/EventDriven/StrictBoundary.lean#L57) |
| 适用限制 | 无需坐标完备或极值取到。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-049"></a>

### EVT-049 · 一阶输出微分非零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonzero differential of a degree one output |
| 来源 | [第 7.2.1 节 · 定理 7.1（项目推论）](Chapter7Coverage.md#safety721) |
| 数学假设 | 真实输出在指定域的输入相对阶为一。 |
| 数学结论 | 域内每点的输出微分非零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.differential_ne_zero`](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L30) |
| 适用限制 | 坐标阶数不能代替输出阶数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-050"></a>

### EVT-050 · 给定监测界的单段安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Single hold safety under monitored bounds |
| 来源 | [第 7.2.1 节 · 定理 7.1（项目推论）](Chapter7Coverage.md#safety721) |
| 数学假设 | 共同保持解、驻域、安全起点、中心一致、真实输出一阶且比较函数在零点为零。有效行非负，监测量满足闭界，速差在右端点前严格达标。 |
| 数学结论 | 闭段上真实输出和真实一阶 CBF 表达式均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Bound.on_hold`](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L39) |
| 适用限制 | 分项或合并证书均可用，不预设整段安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-051"></a>

### EVT-051 · 定理 7.1 的首次分量触界单段版

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Theorem 7.1 on one component-triggered hold |
| 来源 | [第 7.2.1 节 · 定理 7.1（条件修正版）](Chapter7Coverage.md#safety721) |
| 数学假设 | 监测与输入通道均有限，具有精确分项极值证书 `Exact`，且 `0 ≤ R.row u`。在 $[a,b_\ast]$ 上，真实轨迹 $x$ 与模型轨迹 $y$ 共用合规常指令，$x(t)\in D$、$y(t)\in C.X$，真实速度连续。`MatchesOutput` 要求输出在真实域 $D$ 和模型域 $B$ 各有一阶证书。起点真实输出非负，`C.center` 等于 $y(a)$，$\alpha(0)=0$。按本段新指令核验误差、速差、模型位移各分量严格入盒，$b_\ast>a$ 是任一分量首次触界的时刻。 |
| 数学结论 | 对每个 $t\in[a,b_\ast]$，真实输出及真实一阶 CBF 表达式均非负。闭段终点 $b_\ast$ 仍按切换前的旧指令计算。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem71_on_hold`](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L77) |
| 适用限制 | $B$ 是模型相对阶证书域，未要求整段 $y(t)\in B$。[下游算例](../integration/Downstream/IntegralDemo/RobustHold.lean#L108)区分三个域。在下一段调用本定理前须按新指令[重新核验严格起步](Assumptions.md#restart-conflict-152)。未证明下一段可行、全时覆盖或整向量同时触界版本。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-052"></a>

### EVT-052 · 无触发时的有限时域安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety on a finite hold without a hit |
| 来源 | [第 7.2.1 节 · 定理 7.1（项目推论）](Chapter7Coverage.md#safety721) |
| 数学假设 | 有限监测与输入通道，有效界 `Bound` 的鲁棒行非负。真实输出在 $D$ 上为一阶。$[a,b]$ 上给定同一合规常指令的共同保持解， $x(t)\in D$、$y(t)\in C.X$，真实速度连续。起点输出非负，`C.center` 为 $y(a)$，$\alpha(0)=0$。监测量在 $a$ 严格入盒，在 $(a,b]$ 无分量触界。 |
| 数学结论 | 所给闭段内真实输出及真实一阶 CBF 表达式非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Bound.no_hit`](../ILeanSafeAutonomyCBF/EventDriven/Safety.lean#L90) |
| 适用限制 | 无需模型侧相对阶证书。不延长给定解的时间域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-053"></a>

### EVT-053 · 事件决策的三条可行条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Three constraints of an event decision |
| 来源 | [第 7.2.1 节 · 式 (7.17)（项目推论）](Chapter7Coverage.md#program721) |
| 数学假设 | 给定事件数据 `Q : Program E U κ`、有限输入通道、坐标 $u$ 和自由实数松弛 $\delta$。模型输入集等于输入盒。记物理指令为 `w = command Q.dir u`，$V(z)=\lVert z-K\rVert^2$，$K$ 为 `Q.target`。 |
| 数学结论 | `Q.point.Feasible (u, δ)` 当且仅当 `w ∈ Q.model.inputs`、`0 ≤ Q.R.row u` 和 `Q.model.clfValue V Q.ε Q.y w ≤ δ` 同时成立。松弛只作用于第三项。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.feasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L76) |
| 适用限制 | 事件点代数等价本身无需可微性。要把第三项解释为沿模型解的初始右导数加 $\epsilon V$，可在正长闭段上给出同一常指令的共同解，核对 `y 0 = Q.y` 及 $V$ 在该点 Fréchet 可微（[EVT-259](#evt-259)）。对整段作导数解释时，另核对两侧初值与沿途可微性（[EVT-260](#evt-260)）。实内积状态空间可用 [EVT-261](#evt-261)、[EVT-262](#evt-262)。见 [P2-02 可微正例](../Tests/ModelCLF.lean#L96)、[反例 158](Assumptions.md#max-norm-158)和[松弛区间](../integration/Downstream/IntegralDemo/ModelCLF.lean#L144)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-054"></a>

### EVT-054 · 事件问题可行等价于硬约束有解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hard feasibility of the relaxed event problem |
| 来源 | [第 7.2.1 节 · 式 (7.17)（项目推论）](Chapter7Coverage.md#program721) |
| 数学假设 | 同一事件数据，CLF 松弛可自由选择。 |
| 数学结论 | 问题可行当且仅当有同一输入满足输入盒和鲁棒行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.isFeasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L83) |
| 适用限制 | 不推出后继可行或最优解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-055"></a>

### EVT-055 · 提升后的可行决策投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection of lifted feasible decisions |
| 来源 | [第 7.2.1 节 · 式 (7.17)（项目推论）](Chapter7Coverage.md#program721) |
| 数学假设 | 有序列界、固定输入坐标和 CLF 松弛。 |
| 数学结论 | 可取辅助量使提升问题可行，当且仅当原决策可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.lifted_feasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L88) |
| 适用限制 | 不再附加辅助量约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-056"></a>

### EVT-056 · 提升后的最优决策投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection of lifted optimal decisions |
| 来源 | [第 7.2.1 节 · 式 (7.17)（项目推论）](Chapter7Coverage.md#program721) |
| 数学假设 | 有序列界，辅助量不计入目标，原物理输入与松弛成本不变。 |
| 数学结论 | 原决策最优当且仅当存在提升后的最优决策投影至该点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.lifted_optimal_iff`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L99) |
| 适用限制 | 不保证存在或唯一性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-057"></a>

### EVT-057 · 常值控制与松弛的积分代价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integral cost of a constant decision |
| 来源 | [第 7.2.1 节 · 式 (7.17)（项目推论）](Chapter7Coverage.md#program721) |
| 数学假设 | 在给定时长内保持相同输入和相同松弛。 |
| 数学结论 | 被积函数可积，代价等于时长乘单点目标。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.integral_const`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L114) |
| 适用限制 | 成本采用物理输入范数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-058"></a>

### EVT-058 · 同长冻结问题的单点与积分最优等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Optimality for constant decisions over a fixed duration |
| 来源 | [第 7.2.1 节 · 式 (7.17)（项目推论）](Chapter7Coverage.md#program721) |
| 数学假设 | 比较所有满足同一事件约束的常值决策，时长相同且严格为正。 |
| 数学结论 | 单点最优等价于可行且该决策的积分代价最小。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.optimal_iff_const_integral`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L123) |
| 适用限制 | 不推出事件时长随输入变化时的全局 OCP 最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-059"></a>

### EVT-059 · 单保持段轨迹可行性的统一提升

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A common lift for trajectory feasibility over a single hold |
| 来源 | [第 7.2.1 节 · 式 (7.17)（项目推论）](Chapter7Coverage.md#program721) |
| 数学假设 | 给定正时长、匹配的初始状态与同一常值输入下的共同解，使用固定的数值包络、有序列界、固定模型和时变松弛。 |
| 数学结论 | 单段轨迹可行当且仅当存在同一个辅助向量，使沿模型状态更新后的提升决策在每一时刻均可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.feasibleOn_iff`](../ILeanSafeAutonomyCBF/EventDriven/Program.lean#L155) |
| 适用限制 | 不以初始 CLF 合规代替段内检查。未假定重构状态安全或最优解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="high-hold"></a>

## 第 7.2.2 节 · 高阶约束与单保持区间安全

<a id="evt-060"></a>

### EVT-060 · 重构输出加速度的逐项展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Expansion of reconstructed acceleration |
| 来源 | [第 7.2.2 节 · 式 (7.21) 的二阶核查（项目推论）](Chapter7Coverage.md#chain722) |
| 数学假设 | 给定模型与误差的位置、速度和加速度向量。 |
| 数学结论 | 分离模型项、误差加速度项和三项含误差速度的二阶微分。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.reconstructedAccel_expand`](../ILeanSafeAutonomyCBF/EventDriven/SecondOrder.lean#L35) |
| 适用限制 | 代数恒等式。作为时间导数使用还需轨迹和可微性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-061"></a>

### EVT-061 · 重构一阶变化率的求导

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative of the reconstructed output rate |
| 来源 | [第 7.2.2 节 · 式 (7.21) 的二阶核查（项目推论）](Chapter7Coverage.md#chain722) |
| 数学假设 | 位置与速度有指定的段内导数，输出的一阶微分在重构点可微。 |
| 数学结论 | 重构率导数等于包含两个混合项的加速度。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.hasDerivWithinAt_reconstructed_rate`](../ILeanSafeAutonomyCBF/EventDriven/SecondOrder.lean#L48) |
| 适用限制 | 这是单点导数见证，未假设二阶微分对称。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-062"></a>

### EVT-062 · 重构信号的二阶时间导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Second time derivative of the reconstructed output |
| 来源 | [第 7.2.2 节 · 式 (7.21) 的二阶核查（项目推论）](Chapter7Coverage.md#chain722) |
| 数学假设 | 唯一微分域内两侧位置和输出逐点可微，给定点有速度导数且输出微分可微。 |
| 数学结论 | 二阶时间导数等于重构加速度。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.iteratedDerivWithin_two_reconstructed`](../ILeanSafeAutonomyCBF/EventDriven/SecondOrder.lean#L59) |
| 适用限制 | 二阶误差导数乘一阶空间微分。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-063"></a>

### EVT-063 · 共同保持解的真实二阶输出

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Second plant output derivative on a joint hold |
| 来源 | [第 7.2.2 节 · 式 (7.21) 的二阶核查（项目推论）](Chapter7Coverage.md#chain722) |
| 数学假设 | 共同常输入解，唯一微分域内一点，模型场与输出微分可微，误差速率有段内导数。 |
| 数学结论 | 真实二阶输出由模型自导数、误差加速度及重构点二阶微分给出。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.iteratedDerivWithin_two_on_hold`](../ILeanSafeAutonomyCBF/EventDriven/SecondOrder.lean#L82) |
| 适用限制 | 不允许在不同状态间直接搬用消项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-064"></a>

### EVT-064 · 零阶槽还原真实误差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recovery of the actual error from slot zero |
| 来源 | [第 7.2.2 节 · 式 (7.21) 的一般阶递推（项目推论）](Chapter7Coverage.md#chain722) |
| 数学假设 | 误差序列长度为正。 |
| 数学结论 | 零号槽等于真实状态减去模型状态。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.errorZero_jetAt`](../ILeanSafeAutonomyCBF/EventDriven/HighChain.lean#L22) |
| 适用限制 | 未推出任何导数界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-065"></a>

### EVT-065 · 误差导数序列的段内动力学

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Dynamics of the lifted error derivatives |
| 来源 | [第 7.2.2 节 · 式 (7.21) 的一般阶递推（项目推论）](Chapter7Coverage.md#chain722) |
| 数学假设 | 共同常输入解，误差在唯一微分域上具有 m 阶连续导数。 |
| 数学结论 | 模型按原场演化，各误差槽逐级移位，末槽接收最高阶导数。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.hasDerivWithinAt_jetAt`](../ILeanSafeAutonomyCBF/EventDriven/HighChain.lean#L28) |
| 适用限制 | 不跨重置点求导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-066"></a>

### EVT-066 · 漂移递推与真实链一致的充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sufficient cancellation for the drift recursion |
| 来源 | [第 7.2.2 节 · 式 (7.21) 的一般阶递推（项目推论）](Chapter7Coverage.md#chain722) |
| 数学假设 | 给定层等于漂移递推，各受约束层可微，低层省略的两项之和为零。 |
| 数学结论 | 该点对给定输入和最高阶误差满足完整递推检验。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.consistent_of_tower`](../ILeanSafeAutonomyCBF/EventDriven/HighChain.lean#L63) |
| 适用限制 | 相对阶匹配不能替代消项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-067"></a>

### EVT-067 · 沿保持段的逐层导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative of each lifted level on a hold |
| 来源 | [第 7.2.2 节 · 式 (7.21) 的一般阶递推（项目推论）](Chapter7Coverage.md#chain722) |
| 数学假设 | 共同常输入解、误差光滑性、唯一微分域，当前点通过一致性检验。 |
| 数学结论 | 各低层的段内导数等于下一层减去本层比较项。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.trace_deriv`](../ILeanSafeAutonomyCBF/EventDriven/HighChain.lean#L77) |
| 适用限制 | 不要求各层已经非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-068"></a>

### EVT-068 · 增广链与真实输出链逐级相等

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality of lifted and physical HOCBF levels |
| 来源 | [第 7.2.2 节 · 式 (7.21) 的一般阶递推（项目推论）](Chapter7Coverage.md#chain722) |
| 数学假设 | 正阶、共同保持解、误差光滑且各点一致，域上导数唯一。 |
| 数学结论 | 从第零层到末级残差逐层等于从真实输出求导得到的递推值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.trace_eq_physical`](../ILeanSafeAutonomyCBF/EventDriven/HighChain.lean#L106) |
| 适用限制 | 依赖整段一致性，未从同阶性推导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-069"></a>

### EVT-069 · 严格监测界蕴含闭界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict margins imply closed bounds |
| 来源 | [第 7.2.2 节 · 式 (7.22)、(7.31)（项目推论）](Chapter7Coverage.md#trigger722) |
| 数学假设 | 当前误差、各阶导数及模型位移严格在界内。 |
| 数学结论 | 全部分量满足非严格界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.Inside.within`](../ILeanSafeAutonomyCBF/EventDriven/HighTrigger.lean#L112) |
| 适用限制 | 单个时刻的结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-070"></a>

### EVT-070 · 严格内部排除高阶触界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict interior excludes any contact |
| 来源 | [第 7.2.2 节 · 式 (7.22)、(7.31)（项目推论）](Chapter7Coverage.md#trigger722) |
| 数学假设 | 全部监测量在严格内部。 |
| 数学结论 | 当前时刻没有任一分量触界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.Inside.not_hit`](../ILeanSafeAutonomyCBF/EventDriven/HighTrigger.lean#L115) |
| 适用限制 | 反向需要额外排除越界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-071"></a>

### EVT-071 · 高阶首次触界前后的监测界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Monitor bounds through the first high order contact |
| 来源 | [第 7.2.2 节 · 式 (7.22)、(7.31)（项目推论）](Chapter7Coverage.md#trigger722) |
| 数学假设 | 闭段连续、起点严格在内，终点为其后首次任一分量触界。 |
| 数学结论 | 半开段严格在内，闭段满足闭界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.bounds_until_first`](../ILeanSafeAutonomyCBF/EventDriven/HighTrigger.lean#L119) |
| 适用限制 | 旧段终点不保证新输入下的裕量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-072"></a>

### EVT-072 · 未触界有限段的严格界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict bounds on a contact free finite horizon |
| 来源 | [第 7.2.2 节 · 式 (7.22)、(7.31)（项目推论）](Chapter7Coverage.md#trigger722) |
| 数学假设 | 闭段连续、起点严格在内，其后至终点没有触界。 |
| 数学结论 | 各监测量在给定闭段上严格在内。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.inside_of_no_hit`](../ILeanSafeAutonomyCBF/EventDriven/HighTrigger.lean#L128) |
| 适用限制 | 不假设存在下一事件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-073"></a>

### EVT-073 · 首次高阶触界或永处内部

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First high order contact or perpetual interior |
| 来源 | [第 7.2.2 节 · 式 (7.22)、(7.31)（项目推论）](Chapter7Coverage.md#trigger722) |
| 数学假设 | 有限分量，已有整个未来半轴的连续监测信号，起点严格在内。 |
| 数学结论 | 存在唯一首次触界时刻，或整个未来严格在内。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.first_or_forever`](../ILeanSafeAutonomyCBF/EventDriven/HighTrigger.lean#L135) |
| 适用限制 | 不证明未来解存在或事件列覆盖。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-074"></a>

### EVT-074 · 由轨迹生成连续高阶监测量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of high order observations |
| 来源 | [第 7.2.2 节 · 式 (7.22)、(7.31)（项目推论）](Chapter7Coverage.md#trigger722) |
| 数学假设 | 模型连续，误差具有 m 阶连续导数，时间域上导数唯一。 |
| 数学结论 | 误差、各阶导数和模型位移的全部观测均连续。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.regular_highObserve`](../ILeanSafeAutonomyCBF/EventDriven/HighTrigger.lean#L159) |
| 适用限制 | 依赖同一保持段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-075"></a>

### EVT-075 · 高阶严格起步的分量判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Coordinate test for strict high order margins |
| 来源 | [第 7.2.2 节 · 式 (7.22)、(7.31)（项目推论）](Chapter7Coverage.md#trigger722) |
| 数学假设 | 给定段内导数、观测方向与各阶界。 |
| 数学结论 | 严格内部等价于零阶至 m 阶和位移的逐分量严格不等式。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.inside_highObserve_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighTrigger.lean#L169) |
| 适用限制 | 重置状态不能保证导数满足严格界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-076"></a>

### EVT-076 · 闭监测界与模型盒的对应

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed observations and the model box |
| 来源 | [第 7.2.2 节 · 式 (7.22)、(7.31)（项目推论）](Chapter7Coverage.md#trigger722) |
| 数学假设 | 当前模型状态属于环境域。 |
| 数学结论 | 闭界等价于各阶误差闭界与模型盒成员关系。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.within_highObserve_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighTrigger.lean#L176) |
| 适用限制 | 不包含安全集合的成员关系。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-077"></a>

### EVT-077 · 高阶搜索域的零误差见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero error witness for a nonempty high order domain |
| 来源 | [第 7.2.2 节 · 式 (7.23)–(7.28)（项目推论）](Chapter7Coverage.md#extrema722) |
| 数学假设 | 正阶、中心在域内，零误差序列满足各层初值，各半径非负。 |
| 数学结论 | 模型中心配全零误差和导数属于搜索域，故非空。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.points_nonempty`](../ILeanSafeAutonomyCBF/EventDriven/HighExtrema.lean#L19) |
| 适用限制 | 见证无需是实际轨迹。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-078"></a>

### EVT-078 · 高阶安全搜索域的紧性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compactness of the high order safe domain |
| 来源 | [第 7.2.2 节 · 式 (7.23)–(7.28)（项目推论）](Chapter7Coverage.md#extrema722) |
| 数学假设 | 正阶，模型盒与各阶误差盒紧，各受约束层连续。 |
| 数学结论 | 含安全交集的联合搜索域紧。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.points_compact`](../ILeanSafeAutonomyCBF/EventDriven/HighExtrema.lean#L33) |
| 适用限制 | 部分坐标有界一般不保证盒紧。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-079"></a>

### EVT-079 · 高阶分项极值存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment of high order separate extrema |
| 来源 | [第 7.2.2 节 · 式 (7.23)–(7.28)（项目推论）](Chapter7Coverage.md#extrema722) |
| 数学假设 | 搜索域非空紧，四个标量项和每个输入列在域上连续。 |
| 数学结论 | 存在四个最小值和各列最小、最大值组成的精确证书。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighExact.exists_of_compact`](../ILeanSafeAutonomyCBF/EventDriven/HighExtrema.lean#L69) |
| 适用限制 | 各项可以在不同点取得。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-080"></a>

### EVT-080 · 包含全部输入列的末行展开

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Terminal expansion with full input columns |
| 来源 | [第 7.2.2 节 · 式 (7.21)、(7.24)–(7.29)（项目推论）](Chapter7Coverage.md#row722) |
| 数学假设 | 输入由有限组方向合成。 |
| 数学结论 | 末行等于四个标量项的和加上实际各列与指令分量的乘积和。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.expand`](../ILeanSafeAutonomyCBF/EventDriven/HighRow.lean#L36) |
| 适用限制 | 代数展开，真实链解释需另证一致性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-081"></a>

### EVT-081 · 冻结误差形式的恢复条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Conditions recovering the frozen error expansion |
| 来源 | [第 7.2.2 节 · 式 (7.21)、(7.24)–(7.29)（项目推论）](Chapter7Coverage.md#row722) |
| 数学假设 | 最高阶系数等于输出微分，实际各列等于冻结误差后的列。 |
| 数学结论 | 可把末行写成含冻结列及一阶微分乘最高阶误差的形式。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.frozen_expansion`](../ILeanSafeAutonomyCBF/EventDriven/HighRow.lean#L47) |
| 适用限制 | 两项识别都须核实，且仍须检验低层。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-082"></a>

### EVT-082 · 精确分项极值给出全域界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Certified bounds from separate extrema |
| 来源 | [第 7.2.2 节 · 式 (7.21)、(7.24)–(7.29)（项目推论）](Chapter7Coverage.md#row722) |
| 数学假设 | 四项和各列有精确极值。 |
| 数学结论 | 将余项最小值加到漂移界后得到合法上下界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighExact.bound`](../ILeanSafeAutonomyCBF/EventDriven/HighRow.lean#L63) |
| 适用限制 | 只对指定域有效。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-083"></a>

### EVT-083 · 联合极小值给出全域界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Certified bounds from a joint minimum |
| 来源 | [第 7.2.2 节 · 式 (7.21)、(7.24)–(7.29)（项目推论）](Chapter7Coverage.md#row722) |
| 数学假设 | 精确证书和四项之和的联合最小值。 |
| 数学结论 | 用联合值替换四项分立下界仍得到合法界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighExact.joint`](../ILeanSafeAutonomyCBF/EventDriven/HighRow.lean#L69) |
| 适用限制 | 各输入列仍单独估计。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-084"></a>

### EVT-084 · 高阶分项和不超过联合极小值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Separate sum bounded by the joint minimum |
| 来源 | [第 7.2.2 节 · 式 (7.21)、(7.24)–(7.29)（项目推论）](Chapter7Coverage.md#row722) |
| 数学假设 | 分项极值与联合最小值在同一域取得。 |
| 数学结论 | 四项最小值之和不超过和的最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighExact.sum_le_joint`](../ILeanSafeAutonomyCBF/EventDriven/HighRow.lean#L75) |
| 适用限制 | 未断言必然严格改善。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-085"></a>

### EVT-085 · 四项共同极小点判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common minimizer criterion for four terms |
| 来源 | [第 7.2.2 节 · 式 (7.21)、(7.24)–(7.29)（项目推论）](Chapter7Coverage.md#row722) |
| 数学假设 | 精确极值及联合最小值存在。 |
| 数学结论 | 分项和等于联合值当且仅当存在四项共同极小点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighExact.sum_eq_joint_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighRow.lean#L81) |
| 适用限制 | 无需输入列同点取极值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-086"></a>

### EVT-086 · 合并四项后鲁棒行的比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Comparison of separate and joint robust rows |
| 来源 | [第 7.2.2 节 · 式 (7.21)、(7.24)–(7.29)（项目推论）](Chapter7Coverage.md#row722) |
| 数学假设 | 有限输入方向，精确极值及联合最小值存在，采用相同列界。 |
| 数学结论 | 任意同一指令下，分项行不超过合并行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighExact.row_le_joint`](../ILeanSafeAutonomyCBF/EventDriven/HighRow.lean#L100) |
| 适用限制 | 只比较鲁棒行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-087"></a>

### EVT-087 · 高阶鲁棒行控制真实末行的下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Certified lower bound for the lifted terminal row |
| 来源 | [第 7.2.2 节 · 式 (7.21)、(7.24)–(7.29)（项目推论）](Chapter7Coverage.md#row722) |
| 数学假设 | 有效界，当前点在安全搜索域，有限输入方向。 |
| 数学结论 | 逐列按符号取端点的鲁棒行不超过增广末行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighBound.row_le`](../ILeanSafeAutonomyCBF/EventDriven/HighRow.lean#L104) |
| 适用限制 | 用于真实轨迹还需递推一致性和域内证明。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-088"></a>

### EVT-088 · 最高阶误差内点给出严格改善

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict improvement at an interior highest error derivative |
| 来源 | [第 7.2.2 节 · 式 (7.21)、(7.24)–(7.29)（项目推论）](Chapter7Coverage.md#row722) |
| 数学假设 | 有效界，域内点，有限观测及输入方向，最高阶导数严格在内且对应线性泛函非零。 |
| 数学结论 | 增广末行严格大于鲁棒行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighBound.row_lt`](../ILeanSafeAutonomyCBF/EventDriven/HighRow.lean#L111) |
| 适用限制 | 需要在固定低阶量下容许整个最高阶闭盒。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-089"></a>

### EVT-089 · 高阶列界有序

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ordering of high order column bounds |
| 来源 | [第 7.2.2 节 · 式 (7.28)、(7.30)（项目推论）](Chapter7Coverage.md#program722) |
| 数学假设 | 精确极值证书。 |
| 数学结论 | 每列下界不超过上界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighExact.ordered`](../ILeanSafeAutonomyCBF/EventDriven/HighProgram.lean#L29) |
| 适用限制 | 不要求列在域上同号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-090"></a>

### EVT-090 · 事件提升前后最优解存在等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment before and after lifting an event program |
| 来源 | [第 7.2.2 节 · 式 (7.28)、(7.30)（项目推论）](Chapter7Coverage.md#program722) |
| 数学假设 | 事件程序满足列界有序，方向有限。 |
| 数学结论 | 辅助变量形式存在最优解当且仅当原点态程序存在最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.lifted_hasOptimum_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighProgram.lean#L59) |
| 适用限制 | 不要求所有辅助变量构成紧集。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-091"></a>

### EVT-091 · 紧输入原像下点态可行即取优

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment with a compact input preimage |
| 来源 | [第 7.2.2 节 · 式 (7.28)、(7.30)（项目推论）](Chapter7Coverage.md#program722) |
| 数学假设 | 物理输入盒在指令坐标中的原像紧，采用库内事件目标和自由松弛。 |
| 数学结论 | 点态程序有最优解等价于可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.hasOptimum_iff_of_compact`](../ILeanSafeAutonomyCBF/EventDriven/HighProgram.lean#L69) |
| 适用限制 | 只保证存在性，未证明解唯一或反馈光滑。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-092"></a>

### EVT-092 · 高阶事件点态可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of the high order event problem |
| 来源 | [第 7.2.2 节 · 式 (7.28)、(7.30)（项目推论）](Chapter7Coverage.md#program722) |
| 数学假设 | 精确界、模型输入集等于物理输入盒、正衰减和正罚权、自由 CLF 松弛。 |
| 数学结论 | 存在可行决策当且仅当某指令满足输入盒和高阶鲁棒行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighExact.program_isFeasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighProgram.lean#L96) |
| 适用限制 | 不保证整段 CLF 合规。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-093"></a>

### EVT-093 · 可还原坐标下高阶事件取优判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Optimal solution criterion in recovered input coordinates |
| 来源 | [第 7.2.2 节 · 式 (7.28)、(7.30)（项目推论）](Chapter7Coverage.md#program722) |
| 数学假设 | 点态判据的假设成立，指令合成再取盒坐标逐项还原原指令。 |
| 数学结论 | 有最优解当且仅当存在同时满足输入盒和鲁棒行的指令。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighExact.program_hasOptimum_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighProgram.lean#L103) |
| 适用限制 | 不涉及可变事件时长的动态最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-094"></a>

### EVT-094 · 最高受约束层严格内指保持整链

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict inward motion preserves the constrained chain |
| 来源 | [第 7.2.2 节 · 定理 7.2 的边界论证（项目推论）](Chapter7Coverage.md#safety722) |
| 数学假设 | 正阶导数链、各层初值非负、负侧增益非正、末增益零点归零，安全点上最高受约束层为零时末行严格正。 |
| 数学结论 | 整个闭段上全部受约束层非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.high_chain_nonneg`](../ILeanSafeAutonomyCBF/EventDriven/HighBoundary.lean#L50) |
| 适用限制 | 内指条件只在终点之前检查，结论不含末级残差。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-095"></a>

### EVT-095 · 高阶观测闭界与当前安全合成域成员

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Membership from closed observations and current safety |
| 来源 | [第 7.2.2 节 · 定理 7.2（项目推论）](Chapter7Coverage.md#safety722) |
| 数学假设 | 正阶，模型在域内、中心等于起点模型状态、监测闭界、当前各层非负。 |
| 数学结论 | 实际模型和各阶误差组成搜索点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.mem_points`](../ILeanSafeAutonomyCBF/EventDriven/HighSafety.lean#L25) |
| 适用限制 | 监测本身不能提供最后一项安全假设。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-096"></a>

### EVT-096 · 真实高阶非负链的等价检验

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equivalent test for physical HOCBF inequalities |
| 来源 | [第 7.2.2 节 · 定理 7.2（项目推论）](Chapter7Coverage.md#safety722) |
| 数学假设 | 正阶，共同保持解，误差足够光滑，域上导数唯一且递推逐点一致。 |
| 数学结论 | 真实零至末层都非负等价于增广安全和末行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.physical_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighSafety.lean#L37) |
| 适用限制 | 只比较同一解、同一时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-097"></a>

### EVT-097 · 经认证界下的高阶单段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High order hold safety from certified bounds |
| 来源 | [第 7.2.2 节 · 定理 7.2（项目推论）](Chapter7Coverage.md#safety722) |
| 数学假设 | $m>0$，$a<b$，给定共同保持解，模型轨迹留在 $P.X$，中心为 $y(a)$。误差在 $[a,b]$ 上为 $C^m$，逐点递推一致。所有 $i<m$ 层初值非负，$s<0$ 时 $\alpha_i(s)\le 0$，且 $\alpha_{m-1}(0)=0$。监测量在 $[a,b]$ 内满足闭界，在 $[a,b)$ 内严格入盒。经认证的鲁棒行非负，且在 $[a,b)$ 每一点，鲁棒行严格为正或最高阶误差系数非零。 |
| 数学结论 | 整个闭段真实输出、各受约束层及末行均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighBound.on_hold`](../ILeanSafeAutonomyCBF/EventDriven/HighSafety.lean#L62) |
| 适用限制 | 有限观测及输入方向，不要求极值取到。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-098"></a>

### EVT-098 · 定理 7.2 的首次触界单段条件版

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Conditional Theorem 7.2 through first contact |
| 来源 | [第 7.2.2 节 · 定理 7.2（条件修正版）](Chapter7Coverage.md#safety722) |
| 数学假设 | $m>1$，有限监测与输入通道，具备精确极值证书 `HighExact`，且所用指令的含余项鲁棒行非负。给定共同保持解，模型轨迹留在 $P.X$，中心为 $y(a)$。误差在 $[a,b]$ 上为 $C^m$，逐点递推一致。对每个 $i<m$，第 $i$ 层初值非负，且对所有 $s<0$ 有 $\alpha_i(s)\le 0$。另需 $\alpha_{m-1}(0)=0$。监测量在 $a$ 严格入盒，$b>a$ 是首次分量触界时刻，最高阶误差系数在 $[a,b)$ 处处非零。 |
| 数学结论 | 直至首次触界且含终点，真实输出、受约束层和末行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem72_on_hold`](../ILeanSafeAutonomyCBF/EventDriven/HighSafety.lean#L106) |
| 适用限制 | 即使鲁棒行严格为正，本条仍要求最高阶误差系数非零。若改用严格正行保证严格改善，见 [EVT-097](#evt-097)。本条不推出下一次重置可行、全时解或多段覆盖。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-099"></a>

### EVT-099 · 高阶未触发有限时域安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High order safety on a finite horizon without contact |
| 来源 | [第 7.2.2 节 · 定理 7.2（项目推论）](Chapter7Coverage.md#safety722) |
| 数学假设 | 阶数大于一，正时长，满足经认证界的单段动力学、初值、增益和严格改善条件，严格起步且至终点无触界。 |
| 数学结论 | 给定闭段内真实输出、受约束层和末行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem72_no_hit`](../ILeanSafeAutonomyCBF/EventDriven/HighSafety.lean#L128) |
| 适用限制 | 无须构造虚拟事件，结论限于给定解域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="multi-hold"></a>

## 第 7 章 · 单智能体多段安全与时间覆盖

<a id="evt-100"></a>

### EVT-100 · 将随保持段变化的性质传至指定段

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Propagation of a segment dependent predicate |
| 来源 | [第 7 章 · 有限前缀与时间覆盖（项目推论）](Chapter7Coverage.md#coverage-clock) |
| 数学假设 | 首段起点满足性质，至指定段为止各段内可保持，各相邻端点可传递。 |
| 数学结论 | 指定段的整个闭区间满足该段性质。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.through_piece`](../ILeanSafeAutonomyCBF/EventDriven/Coverage.lean#L25) |
| 适用限制 | 相邻段可以有不同的导数和谓词。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-101"></a>

### EVT-101 · 从分段性质得到闭前缀结论

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common conclusion on a closed prefix |
| 来源 | [第 7 章 · 有限前缀与时间覆盖（项目推论）](Chapter7Coverage.md#coverage-clock) |
| 数学假设 | 各段局部保持、切换传递、初值及各段均可推出同一时间命题。 |
| 数学结论 | 从起点到给定最后一个事件的闭区间均满足结论。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.through_prefix`](../ILeanSafeAutonomyCBF/EventDriven/Coverage.lean#L38) |
| 适用限制 | 最后端点用旧段，不需后继证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-102"></a>

### EVT-102 · 已覆盖时间集上的逐段归纳

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Induction on a covered time domain |
| 来源 | [第 7 章 · 有限前缀与时间覆盖（项目推论）](Chapter7Coverage.md#coverage-clock) |
| 数学假设 | 各段保持、相邻传递，初值成立且各段可推出公共结论，目标域有覆盖。 |
| 数学结论 | 公共结论在目标域逐点成立。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.through_cover`](../ILeanSafeAutonomyCBF/EventDriven/Coverage.lean#L49) |
| 适用限制 | 严格递增本身无法给出半轴覆盖。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-103"></a>

### EVT-103 · 有限前缀接上永久保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joining a finite prefix to a permanent hold |
| 来源 | [第 7 章 · 有限前缀与时间覆盖（项目推论）](Chapter7Coverage.md#coverage-clock) |
| 数学假设 | 同一时间命题在闭前缀与从其右端开始的半轴上均成立。 |
| 数学结论 | 整个未来半轴上命题成立。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.through_tail`](../ILeanSafeAutonomyCBF/EventDriven/Coverage.lean#L61) |
| 适用限制 | 需另证末段解及其保持性质。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-104"></a>

### EVT-104 · 由 Lipschitz 界建立单个监测面的增长界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Face growth bound from Lipschitz continuity |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 起点读数距阈值有指定裕量，监测量在闭段上 Lipschitz 连续。 |
| 数学结论 | 起点裕量及相对起点的线性变化界同时成立。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FaceDwell.of_lipschitzOnWith`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L32) |
| 适用限制 | 仅涉及一个监测分量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-105"></a>

### EVT-105 · 单个监测面达到阈值的时间下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Minimum time to reach one monitored face |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 终点不早于起点。给定裕量和变化上界，增长常数严格为正，终点达到阈值。 |
| 数学结论 | 段长至少为裕量除以增长常数。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FaceDwell.dwell_le`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L40) |
| 适用限制 | 得到严格正下界还需正裕量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-106"></a>

### EVT-106 · 一阶统一裕量保证严格起步

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict initial interior for first order observations |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 所有一阶监测面有共同正裕量并满足增长界。 |
| 数学结论 | 起点误差、速差及位移严格在界内。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.Dwell.inside`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L56) |
| 适用限制 | 只涉及当前段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-107"></a>

### EVT-107 · 一阶首次触界驻留时间下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First order interevent time bound |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 全部分量满足裕量与增长界，增长常数为正，终点是首次触界。 |
| 数学结论 | 实际事件间隔至少为裕量除以增长常数。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.Dwell.dwell_le`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L61) |
| 适用限制 | 一段的下界不能直接推广至整列。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-108"></a>

### EVT-108 · 高阶统一裕量保证严格起步

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict initial interior for high order observations |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 所有高阶监测面有共同正裕量并满足增长界。 |
| 数学结论 | 零阶至最高阶误差与位移的起点严格在界内。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.Dwell.inside`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L80) |
| 适用限制 | 不负责验证高阶物理初值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-109"></a>

### EVT-109 · 高阶首次触界驻留时间下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High order interevent time bound |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 含各阶误差的全体监测面满足增长界和裕量，增长常数为正，终点首次触界。 |
| 数学结论 | 实际间隔至少为裕量除以增长常数。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.Dwell.dwell_le`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L85) |
| 适用限制 | 须包括所有可能触发的分量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-110"></a>

### EVT-110 · 覆盖半轴与实际段长部分和发散等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full time coverage iff elapsed durations diverge |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 给定严格递增的无穷事件序列，每个事件时刻均为有限实数。 |
| 数学结论 | 覆盖从首时刻起的半轴当且仅当实际段长的部分和趋正无穷。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.covers_iff_duration_sum`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L96) |
| 适用限制 | 有限次触发后永久保持应另行处理。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-111"></a>

### EVT-111 · 可变驻留时间下界排除有限聚积

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Divergent dwell lower bounds exclude accumulation |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 逐段时长有下界且该下界的部分和趋正无穷。 |
| 数学结论 | 事件时刻趋正无穷。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.tendsto_of_dwell_sum`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L105) |
| 适用限制 | 下界之和发散是充分条件。下界之和有限不能判定是否聚积。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-112"></a>

### EVT-112 · 统一正驻留时间排除有限聚积

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform positive dwell implies divergent ticks |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 所有事件间隔有同一严格正下界。 |
| 数学结论 | 事件时刻趋正无穷。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.tendsto_of_uniform_dwell`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L113) |
| 适用限制 | 允许更一般的非统一下界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-113"></a>

### EVT-113 · 一阶首次触界与变裕量覆盖判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Variable margin coverage for first order events |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 每段有首次触界和正裕量、正增长界，裕量除以增长常数的部分和发散。 |
| 数学结论 | 每段严格起步且所有闭段覆盖半轴。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.inside_and_covers`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L122) |
| 适用限制 | 还需检验真实输入和安全证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-114"></a>

### EVT-114 · 高阶首次触界与变裕量覆盖判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Variable margin coverage for high order events |
| 来源 | [第 7 章 · 首次触界与非 Zeno 条件（项目推论）](Chapter7Coverage.md#dwell-multi) |
| 数学假设 | 逐段首次触界，全部监测量共同满足正裕量及正增长界，各段比值的部分和发散。 |
| 数学结论 | 每段监测严格起步且闭段覆盖半轴。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.inside_and_covers`](../ILeanSafeAutonomyCBF/EventDriven/Dwell.lean#L133) |
| 适用限制 | 高阶安全层的衔接需独立检验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-115"></a>

### EVT-115 · 可更新模型的一阶闭段结论

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First contact with a refreshed first order model |
| 来源 | [第 7 章 · 定理 7.1 的分段执行（项目推论）](Chapter7Coverage.md#sequence71) |
| 数学假设 | 一阶保持段证书、起点输出非负、任一分量首次触界。 |
| 数学结论 | 该闭段上真实输出和当前输入下的 CBF 残差非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.LowPiece.contact`](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean#L53) |
| 适用限制 | 端点仅使用该段指令。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-116"></a>

### EVT-116 · 一阶永久无触界保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Permanent first order hold without contact |
| 来源 | [第 7 章 · 定理 7.1 的分段执行（项目推论）](Chapter7Coverage.md#sequence71) |
| 数学假设 | 同一条指令在整个未来半轴上有一阶保持证书，起点输出非负且之后无触界。 |
| 数学结论 | 该半轴真实输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.LowPiece.forever`](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean#L63) |
| 适用限制 | 给定全时保持解，未证明其存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-117"></a>

### EVT-117 · 定理 7.1 的有限事件前缀

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Theorem 7.1 on a finite event prefix |
| 来源 | [第 7 章 · 定理 7.1 的分段执行（项目推论）](Chapter7Coverage.md#sequence71) |
| 数学假设 | 同一物理轨迹、输出及其安全初值，前 N 段各有一阶证书和首次触界。 |
| 数学结论 | 首时刻至第 N 次事件的闭前缀输出非负，包含零次事件。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem71_prefix`](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean#L78) |
| 适用限制 | 不要求之后仍可求解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-118"></a>

### EVT-118 · 定理 7.1 的多保持区间条件版

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Conditional Theorem 7.1 across event holds |
| 来源 | [第 7 章 · 定理 7.1 的分段执行（条件修正版）](Chapter7Coverage.md#sequence71) |
| 数学假设 | 同一物理轨迹和输出，逐段共同解、有效界、可行保持指令、严格起步及首次触界，起点安全，目标时间集有覆盖。 |
| 数学结论 | 真实输出在整个指定时间集非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem71_multi`](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean#L93) |
| 适用限制 | 不保证下一指令存在，也不能越过未覆盖的聚积时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-119"></a>

### EVT-119 · 定理 7.1 的有限事件与永久末段

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Theorem 7.1 with a permanent final hold |
| 来源 | [第 7 章 · 定理 7.1 的分段执行（条件修正版）](Chapter7Coverage.md#sequence71) |
| 数学假设 | 有限事件前缀与安全初值，最后一次事件后有固定指令的一阶保持证书，之后无触界。 |
| 数学结论 | 未来整个半轴真实输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem71_tail`](../ILeanSafeAutonomyCBF/EventDriven/LowSequence.lean#L102) |
| 适用限制 | 永久末段须有覆盖整个剩余半轴的共同解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-120"></a>

### EVT-120 · 受约束层的非负性跨段传递

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of constrained level nonnegativity |
| 来源 | [第 7 章 · 高阶重启与换段条件（项目推论）](Chapter7Coverage.md#restart-multi) |
| 数学假设 | 每个低层新段值不低于旧段值，旧段各低层非负。 |
| 数学结论 | 新段起点全部受约束层非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.LayerLink.transfer`](../ILeanSafeAutonomyCBF/EventDriven/Restart.lean#L27) |
| 适用限制 | 逐层不下降为充分条件，未约束末级残差。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-121"></a>

### EVT-121 · 真实递推的共同状态表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State representation of physical levels |
| 来源 | [第 7 章 · 高阶重启与换段条件（项目推论）](Chapter7Coverage.md#restart-multi) |
| 数学假设 | 状态函数给出可微低层递推，输入无关等式成立，给定驻域真实解与唯一微分域。 |
| 数学结论 | 低于输入阶的真实递推等于相应状态函数沿解的取值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.StateLayers.eq_on`](../ILeanSafeAutonomyCBF/EventDriven/Restart.lean#L46) |
| 适用限制 | 只要求生成下一个受约束层所需的可微性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-122"></a>

### EVT-122 · 共同状态函数保证高阶换段衔接

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common state functions link adjacent holds |
| 来源 | [第 7 章 · 高阶重启与换段条件（项目推论）](Chapter7Coverage.md#restart-multi) |
| 数学假设 | 两段共享真实轨迹和切换状态、共同状态函数与增益，满足两侧解及域条件。 |
| 数学结论 | 切换处全部低层可传递。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.StateLayers.link`](../ILeanSafeAutonomyCBF/EventDriven/Restart.lean#L62) |
| 适用限制 | 不要求新旧模型相同，也未给出新段监测裕量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-123"></a>

### EVT-123 · 二阶真实输入阶保证低层衔接

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Second input degree implies a physical level link |
| 来源 | [第 7 章 · 高阶重启与换段条件（项目推论）](Chapter7Coverage.md#restart-multi) |
| 数学假设 | 真实输出输入阶为二，同一真实轨迹分别在两个唯一微分域求解，切换点属于两域且增益相同。 |
| 数学结论 | 真实输出和第一层可直接跨段传递。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.LayerLink.two`](../ILeanSafeAutonomyCBF/EventDriven/Restart.lean#L74) |
| 适用限制 | 输入相关的二阶残差可以跳变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-124"></a>

### EVT-124 · 同步后的高阶严格起步充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict high order restart after state synchronization |
| 来源 | [第 7 章 · 高阶重启与换段条件（项目推论）](Chapter7Coverage.md#restart-multi) |
| 数学假设 | 正阶、模型重置、实际新段共同解与唯一微分域，状态和位移阈值为正。 |
| 数学结论 | 严格起步等价于新输入下的速差严格合规且二至最高阶误差导数逐项严格合规。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.high_inside_reset_iff`](../ILeanSafeAutonomyCBF/EventDriven/Restart.lean#L90) |
| 适用限制 | 只同步状态或校正速差仍可能触及高阶界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-125"></a>

### EVT-125 · 高阶初值的物理与增广表示等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical and lifted initial conditions agree |
| 来源 | [第 7 章 · 高阶保持段的物理递推（项目推论）](Chapter7Coverage.md#sequence72) |
| 数学假设 | 阶数为正，有高阶保持段证书，起点在唯一微分域内。 |
| 数学结论 | 起点增广安全等价于真实输出各受约束层非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighPiece.initial_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighPiece.lean#L49) |
| 适用限制 | 不包含最高阶残差。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-126"></a>

### EVT-126 · 在原导数域上验证闭子段

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High order safety on a closed restriction |
| 来源 | [第 7 章 · 高阶保持段的物理递推（项目推论）](Chapter7Coverage.md#sequence72) |
| 数学假设 | 阶数大于一，有高阶证书、正时长闭前缀、原域导数唯一、物理低层初值合规，半开段严格监测且闭段在界内。 |
| 数学结论 | 以原域计算的真实零至末级递推在该前缀上非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighPiece.on_closed`](../ILeanSafeAutonomyCBF/EventDriven/HighPiece.lean#L62) |
| 适用限制 | 只能在同一保持解上限制时间域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-127"></a>

### EVT-127 · 高阶触界闭段上的物理全链非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | All physical inequalities through high order contact |
| 来源 | [第 7 章 · 高阶保持段的物理递推（项目推论）](Chapter7Coverage.md#sequence72) |
| 数学假设 | 阶数大于一，闭段证书、首次触界与初始低层非负。 |
| 数学结论 | 整个闭段的真实输出、低层和末行均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighPiece.contact`](../ILeanSafeAutonomyCBF/EventDriven/HighPiece.lean#L107) |
| 适用限制 | 使用旧段的单侧导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-128"></a>

### EVT-128 · 高阶永久无触界保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Permanent high order hold without contact |
| 来源 | [第 7 章 · 高阶保持段的物理递推（项目推论）](Chapter7Coverage.md#sequence72) |
| 数学假设 | 阶数大于一，整个未来半轴上的高阶证书、物理低层初值非负且此后无触界。 |
| 数学结论 | 在同一半轴上计算的零至末级递推处处非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighPiece.forever`](../ILeanSafeAutonomyCBF/EventDriven/HighPiece.lean#L118) |
| 适用限制 | 须有实际的全时共同保持解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-129"></a>

### EVT-129 · 高阶前缀指定段的真实全链非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical levels on the final piece of a prefix |
| 来源 | [第 7 章 · 定理 7.2 的分段执行（项目推论）](Chapter7Coverage.md#sequence72) |
| 数学假设 | 阶数大于一，前 $N+1$ 段各有高阶证书和首次触界，首段低层初值非负，切换满足层间传递条件。 |
| 数学结论 | 在编号 N 的闭段上真实零至末级递推非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem72_piece`](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean#L26) |
| 适用限制 | 从零编号，不要求再有后继。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-130"></a>

### EVT-130 · 定理 7.2 的有限闭前缀

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Theorem 7.2 on a finite closed prefix |
| 来源 | [第 7 章 · 定理 7.2 的分段执行（项目推论）](Chapter7Coverage.md#sequence72) |
| 数学假设 | 阶数大于一，非空有限前缀的每段都有高阶证书和首次触界，首段低层初值及段间衔接合规。 |
| 数学结论 | 真实输出在整个闭前缀非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem72_prefix`](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean#L43) |
| 适用限制 | 不声称任意多次重启都可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-131"></a>

### EVT-131 · 活动保持段的真实全链安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | All physical levels of the active event hold |
| 来源 | [第 7 章 · 定理 7.2 的分段执行（项目推论）](Chapter7Coverage.md#sequence72) |
| 数学假设 | 阶数大于一，有逐段证书、首次触界、低层初值与切换衔接，时钟覆盖首时刻后的半轴。 |
| 数学结论 | 每一时刻按活动段的导数求值，零至末级递推全部非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem72_active`](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean#L58) |
| 适用限制 | 切换时选择新段，未要求跨切换点双侧可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-132"></a>

### EVT-132 · 定理 7.2 的多保持区间条件版

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Conditional Theorem 7.2 across event holds |
| 来源 | [第 7 章 · 定理 7.2 的分段执行（条件修正版）](Chapter7Coverage.md#sequence72) |
| 数学假设 | 阶数大于一，有逐段共同解、有效界与递推、严格起步及首次触界，首段低层初值合规，切换层衔接且目标域被覆盖。 |
| 数学结论 | 真实输出在全部指定时刻非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem72_multi`](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean#L71) |
| 适用限制 | 仅对给定执行成立，未证明全时解存在或递归可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-133"></a>

### EVT-133 · 定理 7.2 的有限事件与永久末段

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Theorem 7.2 with a permanent final hold |
| 来源 | [第 7 章 · 定理 7.2 的分段执行（条件修正版）](Chapter7Coverage.md#sequence72) |
| 数学假设 | $m>1$，对每个 $n\le N$，闭段上有同一物理轨迹的高阶证书且右端是首次触界。起点各层 $i<m$ 非负，前缀内部逐段满足 `LayerLink`。在 $\tau_{N+1}$ 向闭半轴末段另证低层衔接，末段有完整证书且严格晚于该时刻不再触界。 |
| 数学结论 | 对所有 $t\ge\tau_0$，物理输出 $g(x(t))\ge0$，包括最后一次切换时刻。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.theorem72_tail`](../ILeanSafeAutonomyCBF/EventDriven/HighSequence.lean#L85) |
| 适用限制 | $N=0$ 仍有一次事件，见[一次制动后永久静止](LibraryUsage.md#brake-tail)及[直接调用](../integration/Downstream/IntegralDemo/BrakeTail.lean#L111)。输出连续不能替代[末次低层衔接](../Tests/EventTailLink.lean#L39)。从起点就永久保持用 [EVT-128](#evt-128)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="multi-agent"></a>

## 第 7 章 · 第 7.2.3 节多智能体扩展

<a id="evt-134"></a>

### EVT-134 · 非零起步后的零点改变三值符号

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero changes the sign of a nonzero reference |
| 来源 | [第 7 章 · 第七类事件的符号语义（项目推论）](Chapter7Coverage.md#sign723) |
| 数学假设 | 初值非零，观测值为零。 |
| 数学结论 | 三值符号与初始符号不同。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignEvent.changed_of_zero`](../ILeanSafeAutonomyCBF/EventDriven/SignEvent.lean#L35) |
| 适用限制 | 不要求穿越零点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-135"></a>

### EVT-135 · 连续系数变号必经零点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuous sign change requires a zero |
| 来源 | [第 7 章 · 第七类事件的符号语义（项目推论）](Chapter7Coverage.md#sign723) |
| 数学假设 | 系数在闭段连续，初值非零，正延迟终点的符号与初值不同。 |
| 数学结论 | 左开右闭区间内存在零点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignEvent.zero_by_changed`](../ILeanSafeAutonomyCBF/EventDriven/SignEvent.lean#L41) |
| 适用限制 | 该点未必是终点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-136"></a>

### EVT-136 · 首次三值符号变化等价于首次零点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First sign change iff first zero |
| 来源 | [第 7 章 · 第七类事件的符号语义（项目推论）](Chapter7Coverage.md#sign723) |
| 数学假设 | 系数在闭段连续且起点非零。 |
| 数学结论 | 首次符号变化与首次触零的时刻判据等价。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignEvent.first_iff_zero`](../ILeanSafeAutonomyCBF/EventDriven/SignEvent.lean#L56) |
| 适用限制 | 零起步时可能失效，触零后必须重新判断。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-137"></a>

### EVT-137 · 非零初值下首次变号或全程同号

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First sign change or permanent sign agreement |
| 来源 | [第 7 章 · 第七类事件的符号语义（项目推论）](Chapter7Coverage.md#sign723) |
| 数学假设 | 给定未来半轴上连续的标量系数，起点非零。 |
| 数学结论 | 存在唯一首次符号变化，或未来符号一直与初始相同。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignEvent.first_or_forever`](../ILeanSafeAutonomyCBF/EventDriven/SignEvent.lean#L75) |
| 适用限制 | 不能推出重置后各列均非零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-138"></a>

### EVT-138 · 连续系数的严格异号没有首个正时刻

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict sign reversal has no first time |
| 来源 | [第 7 章 · 第七类事件的符号语义（项目推论）](Chapter7Coverage.md#sign723) |
| 数学假设 | 系数在起止时刻之间连续。 |
| 数学结论 | 不存在严格异号且此前不曾严格异号的正延迟终点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignEvent.not_first_opposite`](../ILeanSafeAutonomyCBF/EventDriven/SignEvent.lean#L98) |
| 适用限制 | 严格异号集合仍可能非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-139"></a>

### EVT-139 · 系数触零的延迟下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Dwell bound for a zero contact |
| 来源 | [第 7 章 · 第七类事件的符号语义（项目推论）](Chapter7Coverage.md#sign723) |
| 数学假设 | 起点绝对值有下界，变化由正增长常数控制，终点不早于起点且系数为零。 |
| 数学结论 | 持续时间至少为初始幅值下界除以增长常数。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignEvent.dwell_le`](../ILeanSafeAutonomyCBF/EventDriven/SignEvent.lean#L109) |
| 适用限制 | 严格正时间界需正裕量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-140"></a>

### EVT-140 · 六块成对搜索域与重排后的搜索域等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Six-block pair domain equivalence |
| 来源 | [第 7 章 · 式 (7.32) 与共享自车状态（项目推论）](Chapter7Coverage.md#domain723) |
| 数学假设 | 自车与邻居各提供模型状态、状态误差和速差。 |
| 数学结论 | 按物理量重排后属于成对搜索域，当且仅当原两组三元组满足式 (7.32) 的成对条件。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.packPair_mem_iff`](../ILeanSafeAutonomyCBF/EventDriven/PairDomain.lean#L58) |
| 适用限制 | 屏障在重建的物理状态上取值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-141"></a>

### EVT-141 · 联合搜索域非空的共同自车样本判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint domain nonemptiness via a common ego sample |
| 来源 | [第 7 章 · 式 (7.32) 与共享自车状态（项目推论）](Chapter7Coverage.md#domain723) |
| 数学假设 | 共享同一个自车盒，给定逐邻居的盒与安全函数。 |
| 数学结论 | 联合域非空当且仅当存在一个合法自车样本，使每个邻居各有一个相容样本。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.jointPoints_nonempty_iff`](../ILeanSafeAutonomyCBF/EventDriven/PairDomain.lean#L75) |
| 适用限制 | 各对单独非空不够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-142"></a>

### EVT-142 · 安全中心给出联合域见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safe centers witness joint domain membership |
| 来源 | [第 7 章 · 式 (7.32) 与共享自车状态（项目推论）](Chapter7Coverage.md#domain723) |
| 数学假设 | 每个中心的零状态误差和零速差样本合法，中心成对安全。 |
| 数学结论 | 全体中心样本同时属于联合域。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.jointPoints_sync`](../ILeanSafeAutonomyCBF/EventDriven/PairDomain.lean#L86) |
| 适用限制 | 未声称实际重置后的速差为零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-143"></a>

### EVT-143 · 有限完整坐标下的单体样本紧性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compact single-agent sample box |
| 来源 | [第 7 章 · 式 (7.32) 与共享自车状态（项目推论）](Chapter7Coverage.md#domain723) |
| 数学假设 | 有限坐标由连续线性等价给出，模型状态域闭。 |
| 数学结论 | 模型状态、状态误差和速差组成的三元组集合紧。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.AgentBox.samples_compact`](../ILeanSafeAutonomyCBF/EventDriven/PairDomain.lean#L93) |
| 适用限制 | 紧性不保证非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-144"></a>

### EVT-144 · 成对安全搜索域紧性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compact pair search domain |
| 来源 | [第 7 章 · 式 (7.32) 与共享自车状态（项目推论）](Chapter7Coverage.md#domain723) |
| 数学假设 | 两个三元组样本集都紧，成对屏障连续。 |
| 数学结论 | 重排后的成对搜索域紧。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.pairCell_compact`](../ILeanSafeAutonomyCBF/EventDriven/PairDomain.lean#L103) |
| 适用限制 | 极值存在还需非空和目标函数连续等条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-145"></a>

### EVT-145 · 共享自车样本的联合搜索域紧性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compact joint search domain |
| 来源 | [第 7 章 · 式 (7.32) 与共享自车状态（项目推论）](Chapter7Coverage.md#domain723) |
| 数学假设 | 自车及各邻居样本集紧，每个成对屏障连续。 |
| 数学结论 | 共同自车三元组与整族邻居样本的联合域紧。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.jointPoints_compact`](../ILeanSafeAutonomyCBF/EventDriven/PairDomain.lean#L127) |
| 适用限制 | 采用乘积拓扑，未保证联合域非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-146"></a>

### EVT-146 · 共享输入的鲁棒行与两端辅助约束等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common input feasibility via two endpoint inequalities |
| 来源 | [第 7 章 · 多行联合可行性（项目推论）](Chapter7Coverage.md#joint723) |
| 数学假设 | 输入通道有限，各行每个系数下界不大于上界。 |
| 数学结论 | 联合可行当且仅当存在一个允许输入及逐行辅助变量使所有两端约束成立。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.joint_rows_lift_iff`](../ILeanSafeAutonomyCBF/EventDriven/JointControl.lean#L36) |
| 适用限制 | 允许每行不同的辅助量，物理决策必须相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-147"></a>

### EVT-147 · 共同输入保证联合样本的每条模型不等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Simultaneous model inequalities at joint samples |
| 来源 | [第 7 章 · 多行联合可行性（项目推论）](Chapter7Coverage.md#joint723) |
| 数学假设 | 逐对有有效下界，样本属于联合域，指令相同且满足全部鲁棒行。 |
| 数学结论 | 每个邻居的模型 CBF 表达式均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Bound.joint_value`](../ILeanSafeAutonomyCBF/EventDriven/JointControl.lean#L56) |
| 适用限制 | 逐点结论，未假定整段都在联合安全域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-148"></a>

### EVT-148 · 标量共同控制的端点判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Endpoint tests for a scalar common input |
| 来源 | [第 7 章 · 多行联合可行性（项目推论）](Chapter7Coverage.md#joint723) |
| 数学假设 | 每行系数上下界有序，给定标量输入及执行器区间。 |
| 数学结论 | 输入可行等价于零端点常数检验通过并且满足全部上下界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.mem_scalar_rows_iff`](../ILeanSafeAutonomyCBF/EventDriven/JointControl.lean#L99) |
| 适用限制 | 两个端点均需检查，包含跨零情形。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-149"></a>

### EVT-149 · 有界标量输入的联合可行充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact joint feasibility with bounded scalar input |
| 来源 | [第 7 章 · 多行联合可行性（项目推论）](Chapter7Coverage.md#joint723) |
| 数学假设 | 执行器区间有实数端点，每行系数界有序。 |
| 数学结论 | 零端点对应常数非负，且任一下界均不超过任一上界，当且仅当存在共同输入。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.scalar_rows_feasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/JointControl.lean#L125) |
| 适用限制 | 适用于所给鲁棒行，不能外推成闭环递归可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-150"></a>

### EVT-150 · 共同首次事件对每个局部段的截断

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local truncation at the common first event |
| 来源 | [第 7 章 · 共同触发时刻（项目推论）](Chapter7Coverage.md#race723) |
| 数学假设 | 全局触发是局部事件并集或附加事件，给定首次时刻。 |
| 数学结论 | 每个局部事件在该时刻首次发生，或到该时刻仍未发生。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FirstAfter.cut`](../ILeanSafeAutonomyCBF/EventDriven/Race.lean#L27) |
| 适用限制 | 允许并发触发，不要求每对都触界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-151"></a>

### EVT-151 · 共同首次触发必有局部或附加原因

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Witness for the first common event |
| 来源 | [第 7 章 · 共同触发时刻（项目推论）](Chapter7Coverage.md#race723) |
| 数学假设 | 给定并集的首个正延迟触发。 |
| 数学结论 | 至少一个局部事件首次发生，或附加事件首次发生。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FirstAfter.winner`](../ILeanSafeAutonomyCBF/EventDriven/Race.lean#L38) |
| 适用限制 | 原因可以不唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-152"></a>

### EVT-152 · 有限族局部首次时刻的合并

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First event of a finite union |
| 来源 | [第 7 章 · 共同触发时刻（项目推论）](Chapter7Coverage.md#race723) |
| 数学假设 | 族有限，各事件要么有首次正时刻，要么以后从不发生。 |
| 数学结论 | 并集也有首次正时刻或永不发生。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.next_union`](../ILeanSafeAutonomyCBF/EventDriven/Race.lean#L55) |
| 适用限制 | 无穷族的正触发时刻可能向起点聚积。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-153"></a>

### EVT-153 · 合并局部事件族与附加事件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite event family with an extra guard |
| 来源 | [第 7 章 · 共同触发时刻（项目推论）](Chapter7Coverage.md#race723) |
| 数学假设 | 局部族有限，每个局部事件与附加事件均有首个正时刻或始终沉默。 |
| 数学结论 | 全局更新有首个正时刻或始终沉默。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.next_race`](../ILeanSafeAutonomyCBF/EventDriven/Race.lean#L75) |
| 适用限制 | 缺少最小元的非空事件集不满足假设。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-154"></a>

### EVT-154 · 覆盖全部触发原因的驻留时间判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Dwell estimates for every possible event cause |
| 来源 | [第 7 章 · 共同触发时刻（项目推论）](Chapter7Coverage.md#race723) |
| 数学假设 | 共同时间表由逐段首次事件产生，每个可能触发原因均服从该段时长下界，下界部分和趋正无穷。 |
| 数学结论 | 共同时间表覆盖起点以后的整个半轴。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.race_covers`](../ILeanSafeAutonomyCBF/EventDriven/Race.lean#L97) |
| 适用限制 | 只控制部分原因不能调用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-155"></a>

### EVT-155 · 成对监测等价于双方触界的析取

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pair monitoring as a disjunction of contacts |
| 来源 | [第 7 章 · 七类事件与排除聚积（项目推论）](Chapter7Coverage.md#seven723) |
| 数学假设 | 将双方的误差、速差与位移坐标组成不交和。 |
| 数学结论 | 成对坐标触界等价于至少一方触界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.pair_hit`](../ILeanSafeAutonomyCBF/EventDriven/Seven.lean#L33) |
| 适用限制 | 不含输入列事件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-156"></a>

### EVT-156 · 七类事件与成对监测加符号事件等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Seven event families as pair contacts and sign guards |
| 来源 | [第 7 章 · 七类事件与排除聚积（项目推论）](Chapter7Coverage.md#seven723) |
| 数学假设 | 邻居族非空，共用同一个自车监测器。 |
| 数学结论 | 全局七类事件等价于成对监测器任一触界或任一所选列变号。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.seven_eq_race`](../ILeanSafeAutonomyCBF/EventDriven/Seven.lean#L46) |
| 适用限制 | 空邻居族仍须单独保留自车事件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-157"></a>

### EVT-157 · 有限输入列的首次符号事件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First sign event over finitely many columns |
| 来源 | [第 7 章 · 七类事件与排除聚积（项目推论）](Chapter7Coverage.md#seven723) |
| 数学假设 | 所监测列有限、各列在给定半轴连续且起点非零。 |
| 数学结论 | 存在首次正延迟符号变化或以后无符号变化。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.switches_next`](../ILeanSafeAutonomyCBF/EventDriven/Seven.lean#L58) |
| 适用限制 | 列可以不对应全部输入方向。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-158"></a>

### EVT-158 · 七类事件的首次触发或永久无事件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First update or silence for all seven event families |
| 来源 | [第 7 章 · 七类事件与排除聚积（项目推论）](Chapter7Coverage.md#seven723) |
| 数学假设 | 坐标、邻居和符号列有限，给定连续的未来监测迹，盒内严格起步，列初值均非零。 |
| 数学结论 | 全局首次正延迟更新存在，或未来再无更新。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.seven_next`](../ILeanSafeAutonomyCBF/EventDriven/Seven.lean#L74) |
| 适用限制 | 该二分不证明半轴轨迹存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-159"></a>

### EVT-159 · 多列首次符号变化的驻留时间

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Dwell time for the earliest column sign change |
| 来源 | [第 7 章 · 七类事件与排除聚积（项目推论）](Chapter7Coverage.md#seven723) |
| 数学假设 | 各列满足连续性、共同正初值裕量和正增长界，给定首次列触发。 |
| 数学结论 | 段长至少是共同裕量除以增长常数。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.ColumnDwell.dwell_le`](../ILeanSafeAutonomyCBF/EventDriven/Seven.lean#L98) |
| 适用限制 | 不涉及误差与位移监测。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-160"></a>

### EVT-160 · 七类事件的共同驻留时间下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common dwell bound for the seven events |
| 来源 | [第 7 章 · 七类事件与排除聚积（项目推论）](Chapter7Coverage.md#seven723) |
| 数学假设 | 自车、邻居、符号列满足同一正裕量和正增长界，给定共同首次事件。 |
| 数学结论 | 实际保持时长至少为裕量与增长常数的比值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.seven_dwell`](../ILeanSafeAutonomyCBF/EventDriven/Seven.lean#L108) |
| 适用限制 | 须逐段重验，允许同时触发。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-161"></a>

### EVT-161 · 七类事件的非 Zeno 充分条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full coverage for seven event families |
| 来源 | [第 7 章 · 七类事件与排除聚积（项目推论）](Chapter7Coverage.md#seven723) |
| 数学假设 | 逐段验证七类事件驻留条件，正裕量除以正增长常数的部分和趋正无穷。 |
| 数学结论 | 事件时间表覆盖整个未来半轴。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.seven_covers`](../ILeanSafeAutonomyCBF/EventDriven/Seven.lean#L121) |
| 适用限制 | 假定已经给出无限多个有限保持段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-162"></a>

### EVT-162 · 高阶成对事件和符号事件的时间覆盖

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Time coverage for higher order pairs and sign guards |
| 来源 | [第 7 章 · 七类事件与排除聚积（项目推论）](Chapter7Coverage.md#seven723) |
| 数学假设 | 各对含最高阶导数的监测与所选列有逐段正裕量和正增长界，全局首触且驻留下界之和发散。 |
| 数学结论 | 共同时间表覆盖整个未来半轴。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.high_race_covers`](../ILeanSafeAutonomyCBF/EventDriven/Seven.lean#L134) |
| 适用限制 | 仅有一阶监测时不能自动控制高阶导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-163"></a>

### EVT-163 · 一阶多智能体共同保持段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order safety on a common hold |
| 来源 | [第 7 章 · 多智能体安全性（项目推广定理）](Chapter7Coverage.md#safety723) |
| 数学假设 | 每对有一阶保持证书，使用同一物理输入，首端安全，末端为全局首次事件。 |
| 数学结论 | 整个闭段所有输出与同一指令下的 CBF 残差非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.multi_low_hold`](../ILeanSafeAutonomyCBF/EventDriven/MultiSafety.lean#L31) |
| 适用限制 | 在模型化系统中，成对轨迹须取自同一实际执行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-164"></a>

### EVT-164 · 高阶多智能体共同保持段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Higher-order safety on a common hold |
| 来源 | [第 7 章 · 多智能体安全性（项目推广定理）](Chapter7Coverage.md#safety723) |
| 数学假设 | 每对阶数大于一，逐对有共同输入下的高阶证书、低层安全初值及共同首次事件。 |
| 数学结论 | 同一指令给出各对共同解，整段零至末级物理层非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.multi_high_hold`](../ILeanSafeAutonomyCBF/EventDriven/MultiSafety.lean#L48) |
| 适用限制 | 每对导数都在本段计算，提前截断的对象也要有证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-165"></a>

### EVT-165 · 一阶多智能体多段条件安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Multi-agent first-order safety across holds |
| 来源 | [第 7 章 · 多智能体安全性（项目推广定理）](Chapter7Coverage.md#safety723) |
| 数学假设 | 每段共同指令与逐对一阶证书成立，首段输出安全，逐段全局首触，目标时间集有覆盖。 |
| 数学结论 | 已覆盖时间集上全部成对安全函数同时非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.multi_low`](../ILeanSafeAutonomyCBF/EventDriven/MultiSafety.lean#L70) |
| 适用限制 | 不推出下一次求解一定成功。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-166"></a>

### EVT-166 · 高阶多智能体多段条件安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Multi-agent higher-order safety across holds |
| 来源 | [第 7 章 · 多智能体安全性（项目推广定理）](Chapter7Coverage.md#safety723) |
| 数学假设 | 各对高阶证书、共同指令、全局首次事件、首段物理低层安全、逐次低层衔接及时间覆盖成立。 |
| 数学结论 | 目标时间集上每对真实输出均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.multi_high`](../ILeanSafeAutonomyCBF/EventDriven/MultiSafety.lean#L83) |
| 适用限制 | 低层传递须逐对验证，允许不同阶次。各对轨迹可独立给定。共同物理自车须另验[投影一致性](Chapter7Coverage.md#shared-ego)，见[反例 165](Assumptions.md#projection-165)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-167"></a>

### EVT-167 · 自车偏导输入列与成对输入列的识别

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ego partial input column equals the pair column |
| 来源 | [第 7 章 · 同一自车轨迹上的七类事件（项目推论）](Chapter7Coverage.md#safety723) |
| 数学假设 | 成对模型的指定输入方向在邻居分量为零。 |
| 数学结论 | 对自车方向的微分值等于重建实际状态时鲁棒行使用的该列。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.LowPiece.egoColumn_eq`](../ILeanSafeAutonomyCBF/EventDriven/Network.lean#L35) |
| 适用限制 | 若邻居也受这一输入直接作用，须核验完整列。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-168"></a>

### EVT-168 · 七类事件下的全时覆盖和共同安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full coverage and safety for the seven events |
| 来源 | [第 7 章 · 同一自车轨迹上的七类事件（项目推广定理）](Chapter7Coverage.md#safety723) |
| 数学假设 | 非空邻居族、同一自车轨迹与输入、逐对一阶证书及首段安全，监测分解、全局首触、各盒及各列的驻留下界与发散条件成立。 |
| 数学结论 | 时间表覆盖整个未来半轴且全部成对输出同时非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.seven_low`](../ILeanSafeAutonomyCBF/EventDriven/Network.lean#L46) |
| 适用限制 | 给定同步更新的执行，不推出联合决策存在、最优性或异步安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="unknown-acc"></a>

## 第 7 章 · 第 7.3 节未知车辆动力学下的 ACC

<a id="evt-169"></a>

### EVT-169 · 真实车距速率的导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative of the physical range rate |
| 来源 | [第 7 章 · 式 (7.33)–(7.36) 的车距通道（项目推论）](Chapter7Coverage.md#row73) |
| 数学假设 | 速度服从式 (7.33)，前车匀速，车距扰动在段内有给定导数。 |
| 数学结论 | 车距加速度为扰动导数减真实加速度。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.real_accel`](../ILeanSafeAutonomyCBF/EventDriven/GapRow.lean#L55) |
| 适用限制 | 扰动幅值界不给出导数界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-170"></a>

### EVT-170 · 式 (7.36) 的时变修正

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Time varying correction to the gap row |
| 来源 | [第 7 章 · 式 (7.33)–(7.36) 的车距通道（项目推论）](Chapter7Coverage.md#row73) |
| 数学假设 | 在可唯一微分的点给出模型偏移、模型速度及误差速率的导数和值。 |
| 数学结论 | 物理二阶残差等于式 (7.36) 左端加上第二偏移的导数。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.corrected_row`](../ILeanSafeAutonomyCBF/EventDriven/GapRow.lean#L68) |
| 适用限制 | 不对跳变本身求导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-171"></a>

### EVT-171 · 车距加速度重构的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact reconstruction of range acceleration |
| 来源 | [第 7 章 · 式 (7.33)–(7.36) 的车距通道（项目推论）](Chapter7Coverage.md#row73) |
| 数学假设 | 已给出真实扰动、阻力与名义数据。 |
| 数学结论 | 重构加速度等于实际值当且仅当误差二阶项保留增益差与阻力差。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.error_accel_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapRow.lean#L85) |
| 适用限制 | 代数恒等式不保证这些量可测。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-172"></a>

### EVT-172 · 重构车距的一阶导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative of reconstructed clearance |
| 来源 | [第 7 章 · 式 (7.33)–(7.36) 的车距通道（项目推论）](Chapter7Coverage.md#row73) |
| 数学假设 | 保持段满足模型及车距误差的导数关系。 |
| 数学结论 | 名义余量加误差的导数为重构车距速率。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Follows.gap_deriv`](../ILeanSafeAutonomyCBF/EventDriven/GapRow.lean#L104) |
| 适用限制 | 单侧导数按当前时间集取值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-173"></a>

### EVT-173 · 冻结偏移下的车距二阶导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Range acceleration with fixed offsets |
| 来源 | [第 7 章 · 式 (7.33)–(7.36) 的车距通道（项目推论）](Chapter7Coverage.md#row73) |
| 数学假设 | 保持段按同一力执行，两个偏移固定。 |
| 数学结论 | 车距速率的导数为名义加速度的相反数加误差二阶项。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Follows.rate_deriv`](../ILeanSafeAutonomyCBF/EventDriven/GapRow.lean#L108) |
| 适用限制 | 切换后重新取导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-174"></a>

### EVT-174 · 车距两层的闭段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Two gap levels on a closed hold |
| 来源 | [第 7 章 · 式 (7.33)–(7.36) 的车距通道（项目推论）](Chapter7Coverage.md#row73) |
| 数学假设 | 两层初值非负，重构轨迹符合导数关系，整段末行非负。 |
| 数学结论 | 物理车距余量及其一阶辅助量保持非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Follows.safe`](../ILeanSafeAutonomyCBF/EventDriven/GapRow.lean#L117) |
| 适用限制 | 采用单位增益，须另证整段末行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-175"></a>

### EVT-175 · 任意校正后的双通道残差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Two residuals after an arbitrary correction |
| 来源 | [第 7 章 · 式 (7.37) 的重置审查（项目推论）](Chapter7Coverage.md#reset73) |
| 数学假设 | 物理数据在重置两侧一致，允许模型求值速度与控制力切换。 |
| 数学结论 | 新误差对等于旧误差对减校正量加两项失配。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.residual`](../ILeanSafeAutonomyCBF/EventDriven/GapReset.lean#L64) |
| 适用限制 | 旧值与新值均为单侧量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-176"></a>

### EVT-176 · 重置后两阶误差清零判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact cancellation at restart |
| 来源 | [第 7 章 · 式 (7.37) 的重置审查（项目推论）](Chapter7Coverage.md#reset73) |
| 数学假设 | 给出同步前的速度评价点和新旧力。 |
| 数学结论 | 两阶误差同时为零当且仅当校正量包含旧误差及失配。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.zero_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapReset.lean#L70) |
| 适用限制 | 控制器未必知道实际增益。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-177"></a>

### EVT-177 · 累计更新留下的历史项

| 属性 | 内容 |
| --- | --- |
| 英文名称 | History remaining after cumulative updates |
| 来源 | [第 7 章 · 式 (7.37) 的重置审查（项目推论）](Chapter7Coverage.md#reset73) |
| 数学假设 | 第 k 项为当前事件的实际创新，按式 (7.37) 更新旧偏移。 |
| 数学结论 | 新误差对等于失配减去先前各项之和。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.cumulative`](../ILeanSafeAutonomyCBF/EventDriven/GapReset.lean#L78) |
| 适用限制 | 第零项由调用者指定。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-178"></a>

### EVT-178 · 累计更新的严格再入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict restart after cumulative updates |
| 来源 | [第 7 章 · 式 (7.37) 的重置审查（项目推论）](Chapter7Coverage.md#reset73) |
| 数学假设 | 当前项与切换前误差一致，给出两个误差半径。 |
| 数学结论 | 对历史和、评价点与力差的两个绝对值检验等价于严格再入。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.cumulative_inside_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapReset.lean#L85) |
| 适用限制 | 另需同步位置、速度并检查其他监测通道。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-179"></a>

### EVT-179 · 单次增量后的剩余误差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Mismatch after a single innovation |
| 来源 | [第 7 章 · 式 (7.37) 的重置审查（项目推论）](Chapter7Coverage.md#reset73) |
| 数学假设 | 以当前一次误差对修正两个偏移。 |
| 数学结论 | 更新后只剩求值速度差和力切换引起的失配。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.increment`](../ILeanSafeAutonomyCBF/EventDriven/GapReset.lean#L94) |
| 适用限制 | 这是替代更新律。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-180"></a>

### EVT-180 · 同步速度后换力的严格再入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict entry under a new force |
| 来源 | [第 7 章 · 式 (7.37) 的重置审查（项目推论）](Chapter7Coverage.md#reset73) |
| 数学假设 | 在同步速度处用旧力重算创新并作单次校正。 |
| 数学结论 | 速率半径严格正且增益差乘力跳幅小于质量乘二阶半径，恰好保证两阶严格再入。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.synced_inside_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapReset.lean#L100) |
| 适用限制 | 未检查后续时间内的增长。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-181"></a>

### EVT-181 · 全允许力区间的重启判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform restart over a force interval |
| 来源 | [第 7 章 · 式 (7.37) 的重置审查（项目推论）](Chapter7Coverage.md#reset73) |
| 数学假设 | 旧力属于有界闭区间，速度已同步并作单次校正。 |
| 数学结论 | 全部允许新力都能严格再入当且仅当最远端点满足跳幅判据且一阶半径为正。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.synced_all_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapReset.lean#L109) |
| 适用限制 | 不推出整个区间均满足安全行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-182"></a>

### EVT-182 · 二次阻力下的最坏速度

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Worst speed under quadratic drag |
| 来源 | [第 7 章 · 全盒鲁棒力与冻结优化（项目推论）](Chapter7Coverage.md#program73) |
| 数学假设 | 速度区间上阻力为二次式且二次系数正，质量正。 |
| 数学结论 | 将阻力除以质量再减二倍速度所得函数的顶点截到区间即得最小点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.quadratic_minimum`](../ILeanSafeAutonomyCBF/EventDriven/GapProgram.lean#L47) |
| 适用限制 | 含符号阻力须验证所用分支。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-183"></a>

### EVT-183 · 五维独立盒的鲁棒行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact row test on the independent box |
| 来源 | [第 7 章 · 全盒鲁棒力与冻结优化（项目推论）](Chapter7Coverage.md#program73) |
| 数学假设 | 给定最坏速度和非负半径。 |
| 数学结论 | 对盒内所有点的行非负当且仅当最坏速度与其余四个下端点组成的点通过检验。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Minimum.robust_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapProgram.lean#L77) |
| 适用限制 | 未利用可达性或安全域的相关约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-184"></a>

### EVT-184 · 鲁棒行给出的力上限

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Force cap from the robust row |
| 来源 | [第 7 章 · 全盒鲁棒力与冻结优化（项目推论）](Chapter7Coverage.md#program73) |
| 数学假设 | 质量严格正并固定最坏点。 |
| 数学结论 | 最坏点鲁棒行非负等价于输入不超过解析上限。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.cap_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapProgram.lean#L126) |
| 适用限制 | 物理力界另取交集。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-185"></a>

### EVT-185 · 物理力和鲁棒行的联合约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Force interval with a robust gap constraint |
| 来源 | [第 7 章 · 全盒鲁棒力与冻结优化（项目推论）](Chapter7Coverage.md#program73) |
| 数学假设 | 最坏速度证书与力界已给定。 |
| 数学结论 | 硬可行等价于满足物理力界以及整个独立盒上的鲁棒行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.hard_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapProgram.lean#L131) |
| 适用限制 | 松弛量仅用于速度跟踪。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-186"></a>

### EVT-186 · 冻结可行性的最小力判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility at the minimum allowed force |
| 来源 | [第 7 章 · 全盒鲁棒力与冻结优化（项目推论）](Chapter7Coverage.md#program73) |
| 数学假设 | 允许力区间非空，跟踪行可自由松弛。 |
| 数学结论 | 冻结问题可行当且仅当最小允许力通过最坏点检验。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.feasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapProgram.lean#L136) |
| 适用限制 | 不蕴含下个决策仍可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-187"></a>

### EVT-187 · 冻结车距问题的二次规划表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic program representation of the frozen gap problem |
| 来源 | [第 7 章 · 全盒鲁棒力与冻结优化（项目推论）](Chapter7Coverage.md#program73) |
| 数学假设 | 固定参考阻力、质量、目标及松弛罚权。 |
| 数学结论 | 受限力区间与仿射跟踪行给出二次规划。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.quadratic`](../ILeanSafeAutonomyCBF/EventDriven/GapProgram.lean#L146) |
| 适用限制 | 目标偏移的选择会影响最优力。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-188"></a>

### EVT-188 · 冻结最优解唯一性的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique optimizer exactly when feasible |
| 来源 | [第 7 章 · 全盒鲁棒力与冻结优化（项目推论）](Chapter7Coverage.md#program73) |
| 数学假设 | 质量正，松弛罚权严格正，硬约束为闭区间。 |
| 数学结论 | 完整力与松弛量的最优对唯一存在当且仅当问题可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.unique_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapProgram.lean#L152) |
| 适用限制 | 不推出积分目标最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-189"></a>

### EVT-189 · 传感器裕量推出全段在盒

| 属性 | 内容 |
| --- | --- |
| 英文名称 | From sampled margins to continuous box membership |
| 来源 | [第 7 章 · 传感器裕量与递归可行性（项目推论）](Chapter7Coverage.md#hold73) |
| 数学假设 | 采样覆盖、测量误差、最大读数年龄、五通道变化界及收紧检查成立。 |
| 数学结论 | 每个受覆盖时刻均属于原监测盒。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Guard.contains`](../ILeanSafeAutonomyCBF/EventDriven/GapHold.lean#L56) |
| 适用限制 | 误差加速度的变化界需要独立证据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-190"></a>

### EVT-190 · 采样监测下的单段物理安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical safety with buffered sampling |
| 来源 | [第 7 章 · 传感器裕量与递归可行性（项目推论）](Chapter7Coverage.md#hold73) |
| 数学假设 | 同一硬可行力驱动整段，初始两层非负且传感器裕量成立。 |
| 数学结论 | 闭段上真实车距余量与一阶辅助量均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.safe_hold`](../ILeanSafeAutonomyCBF/EventDriven/GapHold.lean#L78) |
| 适用限制 | 不依赖连续首次触界，须独立检查覆盖和变化界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-191"></a>

### EVT-191 · 制动裕量推出冻结可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A sufficient braking reserve for feasibility |
| 来源 | [第 7 章 · 传感器裕量与递归可行性（项目推论）](Chapter7Coverage.md#hold73) |
| 数学假设 | 同步中心、接近速度下界及模型速率偏差受控，制动能力覆盖误差预算，一阶辅助量非负。 |
| 数学结论 | 最小允许力满足鲁棒硬约束，因此存在可行决策。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.Reserve.feasible`](../ILeanSafeAutonomyCBF/EventDriven/GapHold.lean#L96) |
| 适用限制 | 充分条件，未声称必要。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-192"></a>

### EVT-192 · 有限多段递归可行与采样间安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive feasibility and intersample safety on a finite horizon |
| 来源 | [第 7 章 · 传感器裕量与递归可行性（项目推论）](Chapter7Coverage.md#hold73) |
| 数学假设 | 初始两层非负，所有 $i\le N$ 的决策点均有制动预算。对每个 $i<N$，若该点 QP 可行，则指定返回值 $z_i$ 是最优对。若 $z_i$ 最优，则同一力在该闭段满足 `Follows` 且有 `Guard` 监测证书。各段读数还原同一物理余量和速率。 |
| 数学结论 | 含终点的 $N+1$ 个决策点均可行且有唯一最优对，前 $N$ 段执行指定最优对，整个闭时域两层安全。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Execution.recursive`](../ILeanSafeAutonomyCBF/EventDriven/GapHold.lean#L124) |
| 适用限制 | 不构造任意随机样本下的全局解，终点不要求再执行一段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="restart-program"></a>

## 第 7 章 · 算法 1 的指令切换与严格重启

<a id="evt-193"></a>

### EVT-193 · 带重启裕量的单个决策判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of a guarded decision |
| 来源 | [第 7 章 · 算法 1 换指令后的严格重启（项目推论）](Chapter7Coverage.md#restart-program) |
| 数学假设 | 给定冻结问题、速差估计、裕量与一对输入坐标和松弛量。 |
| 数学结论 | 该对可行当且仅当原问题可行条件及每个速差裕量约束同时成立。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.guarded_feasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean#L48) |
| 适用限制 | 只分解约束，尚未要求上界可靠或裕量为正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-194"></a>

### EVT-194 · 带重启裕量的共同输入判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A common input for the robust row and the restart bounds |
| 来源 | [第 7 章 · 算法 1 换指令后的严格重启（项目推论）](Chapter7Coverage.md#restart-program) |
| 数学假设 | 原冻结问题采用自由 CLF 松弛，给定各坐标的速差估计与裕量。 |
| 数学结论 | 存在可行对当且仅当同一坐标向量满足物理输入限制、鲁棒行及所有裕量约束。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.guarded_isFeasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean#L54) |
| 适用限制 | 不允许各行分别选输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-195"></a>

### EVT-195 · 通过重启筛选的原最优解决策保持最优

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of an accepted optimum |
| 来源 | [第 7 章 · 算法 1 换指令后的严格重启（项目推论）](Chapter7Coverage.md#restart-program) |
| 数学假设 | 原问题的一个最优对满足所有新增不等式。 |
| 数学结论 | 这一对也是加入裕量后的最优对。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.guarded_optimal_of_optimal`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean#L61) |
| 适用限制 | 未通过筛选时不能沿用，也不能仅凭该对被拒绝断言无解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-196"></a>

### EVT-196 · 闭裕量问题的最优解存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment under closed reserve constraints |
| 来源 | [第 7 章 · 算法 1 换指令后的严格重启（项目推论）](Chapter7Coverage.md#restart-program) |
| 数学假设 | 输入盒在决策坐标下的原像紧，各速差估计对物理输入连续。 |
| 数学结论 | 加入裕量的问题有最优解当且仅当它可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.guarded_hasOptimum_iff`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean#L69) |
| 适用限制 | 不保证唯一性或约束线性。物理输入盒紧未必足够。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-197"></a>

### EVT-197 · 严格重启与正裕量可行等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict restart via a positive common margin |
| 来源 | [第 7 章 · 算法 1 换指令后的严格重启（项目推论）](Chapter7Coverage.md#restart-program) |
| 数学假设 | 监测坐标有限，取同步点新指令下的真实速差幅值。 |
| 数学结论 | 有原硬可行输入能严格重启，当且仅当存在某个正裕量使精确筛选问题可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.canRestart_iff`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean#L95) |
| 适用限制 | 包括空监测族。指定裕量和保守估计不具备一般必要性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-198"></a>

### EVT-198 · 严格重启与某个闭裕量问题取优等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict restart via attainment for some positive margin |
| 来源 | [第 7 章 · 算法 1 换指令后的严格重启（项目推论）](Chapter7Coverage.md#restart-program) |
| 数学假设 | 监测族有限，输入坐标域紧，每个真实速差幅值对输入连续。 |
| 数学结论 | 严格重启可行当且仅当某个正裕量下的精确闭约束问题有最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.canRestart_iff_hasOptimum`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean#L116) |
| 适用限制 | 不推出开约束问题能取到最小值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-199"></a>

### EVT-199 · 用旧读数与切换失配认证速差界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Certification from a reset and switch mismatch |
| 来源 | [第 7 章 · 算法 1 换指令后的严格重启（项目推论）](Chapter7Coverage.md#restart-program) |
| 数学假设 | 满足同步重置。每个原硬可行输入下，校正后旧残差与切换失配的投影绝对值之和均受给定估计控制。 |
| 数学结论 | 该估计逐坐标覆盖新指令下的真实速差幅值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.certifies_of_reset`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean#L125) |
| 适用限制 | 需另证失配界，单凭重置前的读数不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-200"></a>

### EVT-200 · 认证裕量可行推出严格重启可行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Soundness of the certified restart filter |
| 来源 | [第 7 章 · 算法 1 换指令后的严格重启（项目推论）](Chapter7Coverage.md#restart-program) |
| 数学假设 | 估计覆盖所有原硬可行输入的真实速差幅值，裕量为正且筛选后可行。 |
| 数学结论 | 存在同一个原硬可行输入，所有速差坐标均严格小于阈值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.guarded_canRestart`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean#L135) |
| 适用限制 | 是充分条件，未证明未通过筛选的所有指令都不可重启。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-201"></a>

### EVT-201 · 返回指令在重置后严格入盒

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict entry for the returned command |
| 来源 | [第 7 章 · 算法 1 换指令后的严格重启（项目推论）](Chapter7Coverage.md#restart-program) |
| 数学假设 | 认证上界、正裕量、带裕量可行对、同步重置、决策点与模型起点一致，状态误差与位移阈值均正。 |
| 数学结论 | 按该对实际下发指令时，三类监测量在起点均严格入盒。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.guarded_inside`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean#L145) |
| 适用限制 | 没有假设已知下一事件，也未保证后续驻留时长。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-202"></a>

### EVT-202 · 带重启筛选的定理 7.1 单段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety through first contact after a guarded decision |
| 来源 | [第 7 章 · 算法 1 换指令后的严格重启（项目推论）](Chapter7Coverage.md#restart-program) |
| 数学假设 | 有限监测与输入通道。在原硬可行集上，$G$ 逐分量给出速差绝对值的上界，$\eta>0$，实际决策对通过闭裕量筛选且可行。按 `IsModelReset` 重置，`Q.y` 和 `C.center` 均为 $y(a)$，状态误差和模型位移半径均为正。具备精确极值证书 `Exact`，$\alpha(0)=0$，起点输出非负。`MatchesOutput` 要求真实域 $D$ 和模型域 $B$ 各有一阶证书。$[a,b]$ 上给定所选指令的共同保持解，$x(t)\in D$、$y(t)\in C.X$，真实速度连续，$b>a$ 是首次分量触界时刻。 |
| 数学结论 | 闭保持段上真实安全函数及一阶 CBF 表达式均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.guarded_safe_on_hold`](../ILeanSafeAutonomyCBF/EventDriven/RestartProgram.lean#L158) |
| 适用限制 | 模型轨迹无需全段留在阶证书域 $B$。本条不构造共同解、下一次可行指令或无限段覆盖。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="high-uniform"></a>

## 第 7 章 · 高阶递推一致性与依赖指令的搜索域

<a id="evt-203"></a>

### EVT-203 · 高阶搜索域与监测盒的关系

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order search domain as a safe restriction |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 给定高阶模型、扩展状态和最高阶误差导数。 |
| 数学结论 | 式 (7.23) 中的成员关系等价于满足监测盒条件且所有受约束层均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.mem_points_iff_box_safe`](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean#L36) |
| 适用限制 | 仅有监测读数不足以证明低层安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-204"></a>

### EVT-204 · 监测闭界推出真实数据在盒内

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Actual jet membership from closed monitor bounds |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 阶数为正，模型在域内，中心等于段初模型状态，时刻处的监测值在闭界内。 |
| 数学结论 | 由模型状态、段内各阶误差和最高阶误差导数组成的数据属于监测盒。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.mem_monitorBox`](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean#L42) |
| 适用限制 | 未断言属于安全搜索域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-205"></a>

### EVT-205 · 漂移递推在有限层上的验证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Certifying the constrained prefix of a drift tower |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 阶数为正，前 m 层函数等于漂移递推，各层在盒内逐点可微。 |
| 数学结论 | 零层、各层可微性及末层之前的漂移递推关系成立。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.DriftOn.of_tower`](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean#L63) |
| 适用限制 | 不要求末行及更高层的函数相等，仍需检查遗漏项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-206"></a>

### EVT-206 · 统一一致性与合并消项等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform consistency by cancellation of the omitted sum |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 在独立监测盒上满足漂移递推，给定候选指令集。 |
| 数学结论 | 全候选一致性等价于所有低层的微分在输入方向与最高误差注入方向之和上取零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.DriftOn.uniformOn_iff_cancel`](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean#L71) |
| 适用限制 | 不从相对阶匹配直接推出消项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-207"></a>

### EVT-207 · 独立误差盒上的分项消去判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Separate cancellation on an independent error box |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 漂移递推有效，监测盒内最高阶误差导数可以独立取零。 |
| 数学结论 | 统一一致性等价于每个候选和每个盒内点上，输入项与最高阶误差项分别消去。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.DriftOn.uniformOn_iff_separate`](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean#L85) |
| 适用限制 | 必要性限于整个独立盒。沿单条执行路径可出现非零项相消。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-208"></a>

### EVT-208 · 有限输入列的统一消项条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform cancellation from finitely many input directions |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 漂移递推有效，候选可表示为有限方向的线性组合，盒内各低层分别消去每列和最高误差项。 |
| 数学结论 | 所有候选指令均满足低层一致性。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.DriftOn.uniformOn_of_columns`](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean#L107) |
| 适用限制 | 方向无需线性无关。未要求各方向本身都是允许输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-209"></a>

### EVT-209 · 从统一一致性到闭保持段递推

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform consistency along a closed hold |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 阶数为正，实际指令在认证集内，模型驻域且中心一致，有对应共同解，误差足阶光滑，严格起步并首次触界。 |
| 数学结论 | 闭保持段每个时刻的真实误差数据均满足所选指令的递推一致性。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.UniformOn.on_hold`](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean#L123) |
| 适用限制 | 不预设未来安全，仍需共同解与触界证据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-210"></a>

### EVT-210 · 从冻结可行对到高阶单段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order hold safety from a feasible frozen pair |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 阶数大于一，有限监测，分项极值精确，硬可行命令全体一致。给定可行对、对应共同解、驻域与中心、误差光滑、触发、比较函数和初值条件，半开段最高阶系数非零。 |
| 数学结论 | 直至首次触界，真实输出、全部受约束层及末行均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighExact.safe_of_feasible`](../ILeanSafeAutonomyCBF/EventDriven/HighUniform.lean#L140) |
| 适用限制 | 无须最优性，未保证下一次有解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-211"></a>

### EVT-211 · 按指令选取的安全搜索域

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Search domain for a command-dependent level family |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 模型、方向、阈值和比较函数固定，按物理指令选择层函数。 |
| 数学结论 | 所选搜索域等于公共监测盒与该指令对应的全部非负层条件之交。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.forInput_points`](../ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean#L34) |
| 适用限制 | 取导数时固定指令。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-212"></a>

### EVT-212 · 共同精确搜索域的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Criterion for a common exact search domain |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 给定输入域及依赖输入的层函数族。 |
| 数学结论 | 存在对全部允许输入都精确的同一搜索域，当且仅当任意两个允许输入在每个盒内点给出相同的低层安全判定。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.fixed_points_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean#L41) |
| 适用限制 | 包括空输入域。相同成员关系不保证系数或其极值相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-213"></a>

### EVT-213 · 紧乘积域上的共同界存在性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of common bounds on a compact product |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 允许输入与监测盒的乘积非空且紧，漂移、比较、噪声、余项和每个输入列在乘积域上联合连续。 |
| 数学结论 | 存在同时适用于全部指令及整个监测盒的四项下界和各列有序上下界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.CommonBound.exists_of_compact`](../ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean#L75) |
| 适用限制 | 不推出公共鲁棒行可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-214"></a>

### EVT-214 · 公共界限制到所选安全域

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction of a common bound to a selected domain |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 已给出输入与监测盒上的共同界，物理指令在输入域内。 |
| 数学结论 | 限制到该指令对应的安全搜索域后得到有效的高阶界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.CommonBound.bound`](../ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean#L100) |
| 适用限制 | 所得界无须在所选域上取到。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-215"></a>

### EVT-215 · 公共鲁棒行在全盒上的有效性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | The common robust row bounds the entire monitor box |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 有共同界，物理指令允许，所考察点属于监测盒。 |
| 数学结论 | 统一鲁棒行不超过按同一指令选层并代入同一指令的末行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.CommonBound.row_le`](../ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean#L128) |
| 适用限制 | 未要求各层非负或该点可达，末行的物理解释还需递推一致性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-216"></a>

### EVT-216 · 公共鲁棒行与逐指令精确行的比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Comparison with command-specific exact extrema |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 给定共同界、允许的物理指令和该指令对应搜索域上的分项精确极值。 |
| 数学结论 | 同一输入坐标下，公共鲁棒行不大于逐指令精确行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.CommonBound.row_le_exact`](../ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean#L140) |
| 适用限制 | 比较的是相同分项方式。反向可行性一般不成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-217"></a>

### EVT-217 · 公共界事件问题的可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of the event program with common bounds |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 共同界、与模型相等的输入盒、正 CLF 系数和正罚权，使用自由松弛。 |
| 数学结论 | 冻结问题可行当且仅当有同一坐标向量满足物理输入域和公共鲁棒行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.CommonBound.program_isFeasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean#L165) |
| 适用限制 | 未要求所有可行指令都能重启。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-218"></a>

### EVT-218 · 指令相关递推族的单段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hold safety with command-dependent levels |
| 来源 | [第 7 章 · 式 (7.21)–(7.30) 的高阶递推一致性（项目推论）](Chapter7Coverage.md#high-uniform) |
| 数学假设 | 阶数大于一，有限监测，共同界和可行对，每个允许指令的对应层在全盒一致。另给实际共同解、中心与驻域、光滑误差、比较函数、初值、严格起步与首次触界，半开段行严格正或最高阶系数非零。 |
| 数学结论 | 在实际指令对应的层函数下，闭保持段上真实输出、全部受约束层及末行均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.CommonBound.safe_of_feasible`](../ILeanSafeAutonomyCBF/EventDriven/HighFamily.lean#L174) |
| 适用限制 | 初值也必须按所选指令核对。未推出递归可行或多段安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="full-execution"></a>

## 第 7 章 · 事件时钟、解的延拓与全时执行

<a id="evt-219"></a>

### EVT-219 · 有限时域间隔与时钟发散的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local dwell time iff clock divergence |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 严格递增的无限实数时钟。 |
| 数学结论 | 时钟趋于正无穷，当且仅当任意有限截止时刻之前启动的保持段都有共同正时长下界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.localDwell_iff`](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean#L32) |
| 适用限制 | 下界可依赖截止时刻。结论仅涉及时间。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-220"></a>

### EVT-220 · 一阶监测的有限时域间隔

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local dwell time from first-order faces |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 每段首次触界。在每个有限截止时刻之前启动的段上，所有监测分量有共同正裕量和共同正增长上界。 |
| 数学结论 | 对应时域内的时长下界可取两者之比。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.localDwell`](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean#L54) |
| 适用限制 | 常数按段首所在时域选择，增长估计需覆盖到本段末端。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-221"></a>

### EVT-221 · 高阶监测的有限时域间隔

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Local dwell time from higher-order faces |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 各段首次触界。每个有限时域有共同正裕量和正增长上界，覆盖误差、各阶速差和模型位移。 |
| 数学结论 | 在该时域内启动的段有共同正时长下界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.localDwell`](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean#L63) |
| 适用限制 | 最高阶读数本身有界未必限制其变化速度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-222"></a>

### EVT-222 · 全时执行的时间覆盖

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ray coverage of a full execution |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 给定由相接的真实解、发散时钟和安全性组成的全时执行。 |
| 数学结论 | 从初时起每个时刻都被某个保持段覆盖。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FullExecution.covers`](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean#L85) |
| 适用限制 | 仅对该执行断言。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-223"></a>

### EVT-223 · 全时执行的物理状态连续性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of the stitched physical state |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 给定全时执行，各段物理状态在切换点相等。 |
| 数学结论 | 拼接物理轨迹在整个正向时间射线上连续。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FullExecution.continuous`](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean#L88) |
| 适用限制 | 模型、输入和两侧导数可以跳变。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-224"></a>

### EVT-224 · 全时执行在有限时间内有界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Boundedness on finite horizons |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 给定全时执行和任意有限截止时刻。 |
| 数学结论 | 拼接物理轨迹的范数在初时至截止时刻内有一个有限上界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FullExecution.bounded_prefix`](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean#L93) |
| 适用限制 | 上界可以随截止时刻增大，未断言一致有界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-225"></a>

### EVT-225 · 半开保持段上的物理方程

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical equation on a half-open hold |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 给定全时执行和段号。 |
| 数学结论 | 拼接轨迹在左闭右开段上按实际保持输入满足物理方程。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FullExecution.solution_hold`](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean#L99) |
| 适用限制 | 切换点取新指令，只断言区间内导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-226"></a>

### EVT-226 · 任意前向时刻的活动段与安全性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Active solution and safety at every forward time |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 给定全时执行，考察时刻不早于初时。 |
| 数学结论 | 该时刻属于活动半开段，段内导数满足真实动力学且安全输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FullExecution.active`](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean#L108) |
| 适用限制 | 未推出跨切换点的双侧导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-227"></a>

### EVT-227 · 从逐段传播拼接全时执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full execution by safety propagation |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 各闭段有相接的物理解，时钟发散，初值安全且每段能从安全段首推出整段安全。 |
| 数学结论 | 拼接得到全时安全执行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FullExecution.of_steps`](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean#L117) |
| 适用限制 | 各段的存在、时钟和传播条件需要分别证明。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-228"></a>

### EVT-228 · 从局部后继规则构造全时执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Constructing a full execution from local successors |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 初态就绪且安全。每个就绪安全状态有就绪后继、输入和两端匹配的安全解，满足指定关系和逐段正时长下界，且下界之和发散。 |
| 数学结论 | 存在时钟、事件状态、输入和保持解序列，保留指定后继关系并得到全时执行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.exists_fullExecution`](../ILeanSafeAutonomyCBF/EventDriven/Execution.lean#L130) |
| 适用限制 | 存在性依赖局部规则，不保证所有选择都安全或给出可计算求解器。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-229"></a>

### EVT-229 · 一阶分段证书与全时执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order execution with local dwell time |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 有限监测，逐段一阶证书与首次触界，物理端点相接，初值安全，时钟满足有限时域间隔条件。 |
| 数学结论 | 由各段实际指令和轨迹得到全时安全执行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.low_full_of_localDwell`](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean#L35) |
| 适用限制 | 须给出每段的解及其证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-230"></a>

### EVT-230 · 统一监测界下的一阶全时执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order execution with uniform monitor bounds |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 一阶证书、首次触界、物理衔接和初值安全，所有段所有监测面共享正裕量和正增长上界。 |
| 数学结论 | 时钟发散且一阶保持解给出全时安全执行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.low_full_of_uniform`](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean#L40) |
| 适用限制 | 增长界须覆盖实际监测量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-231"></a>

### EVT-231 · 变间隔下的一阶全时执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order execution with divergent dwell bounds |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 相接的一阶证书、首次触界和安全初值，各段正裕量与正增长上界之比的部分和趋于正无穷。 |
| 数学结论 | 保持解组成全时安全执行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.low_full_of_sum`](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean#L47) |
| 适用限制 | 下界之和发散是充分条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-232"></a>

### EVT-232 · 由一阶事件后继构造全时安全解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a full first-order event execution |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 从就绪且安全的初始状态出发，每个就绪安全状态存在一阶证书、首次触界、相接的就绪后继和规定的更新关系。逐段正裕量与增长上界之比的和发散。 |
| 数学结论 | 存在全时安全执行，逐段保留证书、首次触界、监测界与指定的更新关系。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.exists_low_full_of_step`](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean#L59) |
| 适用限制 | 未预设未来时钟。最优性和重置规则通过后继关系另证，永久保持走独立路径。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-233"></a>

### EVT-233 · 独立保持轨迹的高阶层传播

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Higher-order levels on distinct traces |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 阶数大于一，有限监测，每段高阶证书及首次触界，初始低层非负，旧段末低层非负能传递到新段首。 |
| 数学结论 | 每个闭段内从零层到末层均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.high_piece_levels`](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean#L104) |
| 适用限制 | 结论使用各段自身的导数域，尚未断言时钟发散。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-234"></a>

### EVT-234 · 高阶分段证书与全时执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Higher-order execution with local dwell time |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 高阶层传播条件、物理端点相接和有限时域间隔条件。 |
| 数学结论 | 实际指令下的物理输出全时安全，且拼接轨迹满足分段动力学。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.high_full_of_localDwell`](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean#L114) |
| 适用限制 | 物理连续不能代替高阶层传递。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-235"></a>

### EVT-235 · 统一监测界下的高阶全时执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Higher-order execution with uniform monitor bounds |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 高阶层传播条件、物理衔接及所有段所有监测面的共同正裕量和正增长上界。 |
| 数学结论 | 时钟发散，高阶保持解组成全时安全执行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.high_full_of_uniform`](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean#L120) |
| 适用限制 | 增长界包括最高阶误差监测量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-236"></a>

### EVT-236 · 变间隔下的高阶全时执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Higher-order execution with divergent dwell bounds |
| 来源 | [第 7 章 · 事件触发控制的全时执行条件（项目推论）](Chapter7Coverage.md#full-execution) |
| 数学假设 | 高阶层传播条件、物理衔接和各阶监测界，逐段正裕量与正增长上界之比的部分和趋于正无穷。 |
| 数学结论 | 高阶保持解组成全时安全执行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.high_full_of_sum`](../ILeanSafeAutonomyCBF/EventDriven/FullSafety.lean#L127) |
| 适用限制 | 未推出任意初态的逐段可解性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="gap-margin"></a>

## 第 7 章 · ACC 最优换力、闭裕量与递归可行性

<a id="evt-237"></a>

### EVT-237 · 闭换力窗口与原硬约束的交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hard forces under a closed jump bound |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 给定 ACC 决策、旧力与窗口半径。 |
| 数学结论 | 力属于修正硬区间当且仅当它满足原硬约束且换力幅度不超过半径。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.limited_hard_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L33) |
| 适用限制 | 原硬约束同时包含物理力界和鲁棒车距行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-238"></a>

### EVT-238 · 闭换力窗口下的可行对

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasible decisions inside the force window |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 给定旧力、半径和力与松弛的候选对。 |
| 数学结论 | 修正可行等价于原对可行且力满足窗口。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.limited_feasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L42) |
| 适用限制 | 松弛只能作用于原跟踪约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-239"></a>

### EVT-239 · 闭窗口问题可行的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact feasibility of the force-limited program |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 设下端为物理下限与旧力减半径的较大者。 |
| 数学结论 | 物理力区间与窗口相交，且该下端的最坏车距行非负，当且仅当修正 QP 可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.limited_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L49) |
| 适用限制 | 未保证该力的实际保持解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-240"></a>

### EVT-240 · 保留旧力的可行性检验

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility by retaining the previous force |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 旧力满足本次原硬约束，半径非负。 |
| 数学结论 | 修正问题可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.limited_of_previous`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L56) |
| 适用限制 | 上一次求解可行不能代替当前点的检验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-241"></a>

### EVT-241 · 原最优对在窗口内仍然最优

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of an admissible original minimizer |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 原最优对的换力幅度在闭窗口内。 |
| 数学结论 | 该对也是修正问题的最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.limited_optimal`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L61) |
| 适用限制 | 原最优力被排除时需重新优化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-242"></a>

### EVT-242 · 闭换力窗口保留二次规划形式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic representation with a force window |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 采用原车距模型、二次力代价及松弛代价，窗口在决策前固定。 |
| 数学结论 | 修正问题可表示为具有线性约束的二次规划。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.limited_quadratic`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L71) |
| 适用限制 | 该表示也允许不可行问题。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-243"></a>

### EVT-243 · 闭窗口下唯一最优与可行等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique optimum iff feasible under a closed window |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 决策数据满足正质量与正松弛罚权。 |
| 数学结论 | 修正问题存在唯一的力与松弛最优对，当且仅当可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.limited_unique_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L77) |
| 适用限制 | 结论依赖闭区间结构，开约束可能无法取优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-244"></a>

### EVT-244 · 按窗口修正制动预算

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Braking reserve with the available lower force |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 窗口与力界有交集，以相交区间下端核验制动预算、接近速度、同步和速率失配，第一层非负。 |
| 数学结论 | 闭窗口问题可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.WindowReserve.feasible`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L97) |
| 适用限制 | 预算仅充分，可能排除利用实际车距即可通过的情况。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-245"></a>

### EVT-245 · 同步单次校正的精确换力裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact uniform margin for synchronized updates |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 同步速度下用旧力重新读数并作一次校正，换力半径非负。 |
| 数学结论 | 整个窗口都保留指定的二阶误差裕量，当且仅当增益失配幅值乘半径不超过质量乘剩余阈值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.synced_margin_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L111) |
| 适用限制 | 比较整个窗口，未裁掉违反其他力界的点。增益匹配时无需除法。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-246"></a>

### EVT-246 · 任意偏移校正后的换力误差界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Acceleration bound after an arbitrary correction |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 校正后按旧力评估的二阶误差幅值有界，已知单位质量增益失配上界。 |
| 数学结论 | 换力后的二阶误差幅值不超过基线界加增益界乘换力幅度。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.jump_bound`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L129) |
| 适用限制 | 基线对应新的同步状态和更新后的偏移。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-247"></a>

### EVT-247 · 计入历史创新的换力界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Force-jump bound with cumulative innovations |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 本次样本按旧模型状态和旧力取得。基线界覆盖名义阻力变化与此前创新之和的残差，另给增益失配上界。 |
| 数学结论 | 式 (7.37) 累计更新后的二阶误差满足基线加换力项的界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.cumulative_bound`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L142) |
| 适用限制 | 旧样本非零时通常不能将基线置零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-248"></a>

### EVT-248 · 闭窗口可行对保证两阶误差严格重启

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative restart for any window-feasible pair |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 修正问题可行对，一阶读数严格合格，校正后旧力基线界加增益界乘半径严格小于二阶阈值。 |
| 数学结论 | 用该对中的力重启，一阶和二阶车距误差导数均严格在界内。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.limited_restart`](../ILeanSafeAutonomyCBF/EventDriven/GapMargin.lean#L153) |
| 适用限制 | 还需单独检查状态同步与保持段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-249"></a>

### EVT-249 · 从力窗口读出段首二阶误差界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Start acceleration bound from a force window |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 给定保持预算且实际换力幅度不超过窗口半径。 |
| 数学结论 | 二阶误差段首幅值不超过基线加增益界乘半径。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.HoldBudget.accel_le`](../ILeanSafeAutonomyCBF/EventDriven/GapContinuation.lean#L42) |
| 适用限制 | 需对实际读数验证基线和增益界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-250"></a>

### EVT-250 · 保持预算给出两阶严格重启

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict derivative restart from a hold budget |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 实际读数有保持预算，换力在闭窗口内。 |
| 数学结论 | 新段起点的两阶车距误差导数严格在界内。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.HoldBudget.inside`](../ILeanSafeAutonomyCBF/EventDriven/GapContinuation.lean#L48) |
| 适用限制 | 仅指重启时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-251"></a>

### EVT-251 · 闭窗口同一决策的重启与保持安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restart and hold safety for the same feasible decision |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 闭窗口可行对、同一力的实际动力学和五通道保持预算，初始车距余量与第一层均非负。 |
| 数学结论 | 新段两阶误差导数严格起步，且闭段上车距余量与第一层均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.limited_safe_hold`](../ILeanSafeAutonomyCBF/EventDriven/GapContinuation.lean#L84) |
| 适用限制 | 预算按段首精确读数与段内增长界验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-252"></a>

### EVT-252 · 闭窗口最优执行的有限步递归可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-step recursive feasibility under force windows |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 两层初值非负。各决策点满足修正制动预算，可行时求优，所选力对应实际解与保持预算，物理量和旧力一致。 |
| 数学结论 | 前 N 段安全且采用修正最优对，包含终点的 N+1 次求解均可行且最优解唯一。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.LimitedExecution.recursive`](../ILeanSafeAutonomyCBF/EventDriven/GapContinuation.lean#L121) |
| 适用限制 | 终点未假设或推出下一段存在，未断言无限时域性质。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-253"></a>

### EVT-253 · 相邻实际最优力的跳变量与严格重启

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Actual consecutive force jumps and strict restarts |
| 来源 | [第 7 章 · 式 (7.36)–(7.37) 的换力与保持条件（项目推论）](Chapter7Coverage.md#gap-margin) |
| 数学假设 | 满足闭窗口有限步执行及两层初值条件。 |
| 数学结论 | 每个已执行段相对于前一实际力满足换力界，且两阶误差导数在新段首严格合格。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.LimitedExecution.restarts`](../ILeanSafeAutonomyCBF/EventDriven/GapContinuation.lean#L154) |
| 适用限制 | 初段使用给定旧力。终点没有额外执行段。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="model-clf"></a>

## 第 7.2.1 节 · 模型 CLF 的沿解导数与事件代价

<a id="evt-254"></a>

### EVT-254 · 内积状态空间中平方跟踪误差连续可微

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Differentiability of squared tracking error |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 状态空间为实内积空间，目标 $K$ 固定。 |
| 数学结论 | 函数 $z\mapsto\lVert z-K\rVert^2$ 为 $C^1$，包括 $z=K$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.trackingSq_contDiff`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L30) |
| 适用限制 | 一般赋范空间要核对所访问状态处的可微性，见[反例 158](Assumptions.md#max-norm-158)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-255"></a>

### EVT-255 · 模型轨迹上的逐点链式法则

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise chain rule on the model trajectory |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 给定 `IsJointRunOn`，时刻在时间集内，$V$ 在当前模型状态 Fréchet 可微。 |
| 数学结论 | 模型输出 $V\circ y$ 在时间集内具有导数 $L_fV+L_gV\,u$。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.IsJointRunOn.hasDerivWithinAt_model`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L51) |
| 适用限制 | 结论为 `HasDerivWithinAt`，无需预设导数唯一，也未假设下降。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-256"></a>

### EVT-256 · 模型 CLF 代数值与沿解导数恒等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Algebraic CLF value and derivative on a model run |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 给定共同解，时刻属于时间集且集合内导数唯一，$V$ 在当前模型状态可微。 |
| 数学结论 | `clfValue` 等于集合内模型输出导数加 $\epsilon V(y(t))$。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.IsJointRunOn.clfValue_eq_derivWithin`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L59) |
| 适用限制 | 只用模型轨迹计算 CLF。真实系统的 CLF 需另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-257"></a>

### EVT-257 · 逐点可微条件下的模型松弛行等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Relaxed model row under pointwise differentiability |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 共同解、当前时刻在域内且导数唯一，候选函数在当前模型状态可微。 |
| 数学结论 | 对任意给定衰减系数与松弛量，代数行通过当且仅当相应模型微分不等式通过。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.IsJointRunOn.relaxed_iff_of_differentiableAt`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L66) |
| 适用限制 | 不要求全空间光滑。仅沿某个方向存在右导数不足以替代状态可微性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-258"></a>

### EVT-258 · 内积空间模型的平方跟踪松弛行等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Relaxed squared tracking row in an inner product space |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 实内积状态空间，给定共同解，时刻在域内且集合内导数唯一，目标固定。 |
| 数学结论 | 平方跟踪误差的式 (7.8) 与这一时刻沿模型解的松弛不等式等价。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.IsJointRunOn.relaxed_iff_inner`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L75) |
| 适用限制 | 输入空间可以只赋范。见[原测试调用](../Tests/EventObjective.lean#L54)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-259"></a>

### EVT-259 · 逐点可微条件下的事件决策判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Event decision at a differentiable starting state |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 给定正时长常指令联合解，模型起点为事件状态，平方跟踪误差在此点可微。 |
| 数学结论 | 事件决策可行当且仅当鲁棒行非负且起点模型右导数松弛行通过。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.feasible_iff_deriv_of_differentiableAt`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L100) |
| 适用限制 | 指令合法性由共同解提供。起点通过不保证段内逐点通过。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-260"></a>

### EVT-260 · 逐点可微条件下的闭保持段判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed-hold feasibility at differentiable visited states |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 正时长常指令联合解，初值相符，平方跟踪误差在模型访问的每个状态处可微。 |
| 数学结论 | `FeasibleOn` 等价于固定鲁棒行非负及整个闭段逐点满足模型沿解松弛行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.feasibleOn_iff_deriv_of_differentiableAt`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L112) |
| 适用限制 | 模型解须已给定，端点使用区间内导数。见[最大范数正例](../Tests/ModelCLF.lean#L103)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-261"></a>

### EVT-261 · 内积状态空间的事件决策判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Event decision with an inner product state norm |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 状态空间为实内积空间，正时长常指令联合解的模型起点与事件状态一致。 |
| 数学结论 | 事件决策可行等价于鲁棒行与模型起点右导数松弛行同时通过。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.feasible_iff_deriv_inner`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L128) |
| 适用限制 | 只检验当前决策，见[下游起点判据](../integration/Downstream/IntegralDemo/ModelCLF.lean#L92)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-262"></a>

### EVT-262 · 内积状态空间的闭保持段判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed-hold feasibility with an inner product state norm |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 实内积状态空间，已知正时长常指令联合解和相符的两侧初值。 |
| 数学结论 | 保持段可行等价于固定鲁棒行非负和模型微分不等式在全闭段成立。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.feasibleOn_iff_deriv_inner`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L136) |
| 适用限制 | 允许时变松弛。模型穿过目标时也可用，见[下游全段调用](../integration/Downstream/IntegralDemo/ModelCLF.lean#L100)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-263"></a>

### EVT-263 · 保持段可行性给出模型的松弛下降证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Model relaxed descent certificate from a feasible hold |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 实内积状态空间，事件问题有一份给定的 `FeasibleOn` 证书。 |
| 数学结论 | 同一模型解、常指令和松弛函数满足第 2 章 `RelaxedAlong`，可在子区间调用误差估计。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.FeasibleOn.model_relaxedAlong`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L145) |
| 适用限制 | 由此估计的是模型误差。使用数值上界还须给出松弛预算，见[下游估计](../integration/Downstream/IntegralDemo/ModelCLF.lean#L135)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-264"></a>

### EVT-264 · 物理输入内积下事件代价的二次性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic event cost for a physical input inner product |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 物理输入空间为实内积空间，决策方向族有限。 |
| 数学结论 | 平方指令代价与松弛罚项之和是坐标及松弛量的二次目标。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.quadratic_cost_inner`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L153) |
| 适用限制 | 不要求状态空间有内积。约束行是否仿射另验，见[最大范数输入测试](../Tests/ModelCLF.lean#L123)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-265"></a>

### EVT-265 · 引入符号辅助变量后保持二次目标

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic cost after sign lifting |
| 来源 | [第 7.2.1 节 · 式 (7.8) 的沿解解释与事件代价（项目推论）](Chapter7Coverage.md#model-clf) |
| 数学假设 | 物理输入空间为实内积空间，方向族有限，沿用 `Program.lifted` 的原代价。 |
| 数学结论 | 投影掉符号辅助变量再计算原目标，仍得到二次目标。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.lifted_quadratic_cost_inner`](../ILeanSafeAutonomyCBF/EventDriven/ModelCLF.lean#L168) |
| 适用限制 | 辅助变量不进入代价，未断言严格凸性或最优解唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="objective-transfer"></a>

## 第 7.2.1 节 · 冻结代价排序与原始最优性迁移

<a id="evt-266"></a>

### EVT-266 · 从闭段可行提取起点可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Initial feasibility of a feasible hold |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 给定固定指令、正时长、真实与模型共同执行的 `FeasibleOn` 证据。 |
| 数学结论 | 固定指令与起点松弛组成冻结问题的可行对。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.FeasibleOn.start_feasible`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L30) |
| 适用限制 | 松弛可随时间变化。反方向需要沿途逐点检查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-267"></a>

### EVT-267 · 冻结最优对在可行常值保持段中的比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Frozen optimum versus feasible constant holds |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 冻结最优对在整个保持段可行，另一常值对在同一程序、动力学、初态和时长下也全段可行。 |
| 数学结论 | 前者的事件积分代价不超过后者。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.const_hold_le_of_optimal`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L41) |
| 适用限制 | 允许轨迹随指令改变。结论不覆盖[时变松弛](../Tests/ObjectiveTransfer.lean#L101)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-268"></a>

### EVT-268 · 常值松弛下的罚项差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Penalty gap for constant slack |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 给定原问题 $P$、事件程序 $Q$、轨迹 $x$ 与常松弛 $d$。 |
| 数学结论 | 罚项差为 $\lambda\lVert x(T)-K\rVert^2-Tpd^2$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.penaltyGap_const`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L60) |
| 适用限制 | 终端权重与松弛罚权独立。此式不保证轨迹可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-269"></a>

### EVT-269 · 原始代价与事件积分代价的精确分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact OCP and event cost decomposition |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 非负半轴上 $C(r)=r^2$，同一控制的原始运行项和事件代价被积函数在 $[0,T]$ 上均可积。 |
| 数学结论 | 原始代价等于事件积分代价加上终端罚项与松弛积分罚项之差 $\Delta$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.ocp_cost_eq_integral_add_gap`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L69) |
| 适用限制 | 代价恒等式适用于时变松弛。可行性仍须分别验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-270"></a>

### EVT-270 · 原始代价与冻结点代价的关系

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Original cost along a constant decision |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 非负半轴上 $C(r)=r^2$，物理指令和松弛均为常值。 |
| 数学结论 | $J_{\mathrm{OCP}}=T J_{\mathrm{point}}+\Delta$，其中 $T$ 是原始时长。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.ocp_cost_const`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L84) |
| 适用限制 | 使用原问题的终点状态。冻结时刻的状态不能直接替代终点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-271"></a>

### EVT-271 · 两个决策的代价排序判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pairwise cost ordering criterion |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 原始运行代价为平方范数，两组同长控制及其松弛满足两侧可积性。 |
| 数学结论 | $J_A\le J_B$ 当且仅当 $\Delta_A-\Delta_B\le I_B-I_A$，其中 $I$ 为事件积分。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.ocp_le_iff_gap`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L91) |
| 适用限制 | 各决策使用自己的终点和松弛。不需要预先知道哪个决策较优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-272"></a>

### EVT-272 · 严格反序的罚项差门槛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict reversal threshold |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 同一原始时域，平方运行代价，两组代价分别可积。 |
| 数学结论 | $J_B<J_A$ 当且仅当 $I_B-I_A<\Delta_A-\Delta_B$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.ocp_reverse_iff_gap`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L101) |
| 适用限制 | 若还知道 $I_A<I_B$ 即得严格反序。见[反例 159](Assumptions.md#objective-159)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-273"></a>

### EVT-273 · 相同罚项差下的排序等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ordering under equal penalty gaps |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 平方运行代价，两组代价分别可积，且两组罚项差相等。 |
| 数学结论 | $J_A\le J_B\iff I_A\le I_B$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.ocp_le_iff_of_gap_eq`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L109) |
| 适用限制 | 无需松弛相同。见[随终端距离选择松弛的正例](../Tests/ObjectiveTransfer.lean#L65)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-274"></a>

### EVT-274 · 面向全部原始竞争者的最优性充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Full OCP optimality via penalty gaps |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 平方运行代价。候选原始可行且两侧代价可积。给每个可行且运行代价可积的原始竞争者配备事件代价可积的松弛。 |
| 数学结论 | 候选为原始最优解当且仅当对每个竞争者，其相对罚项差均不超过相应的事件代价优势。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.ocp_isOptimal_iff_gap`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L118) |
| 适用限制 | 松弛仅用于分解代价。不得排除无法执行冻结约束的原始竞争者。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-275"></a>

### EVT-275 · 用冻结最小值的仿射下界迁移最优性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transferring a frozen optimum via an affine lower bound |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 冻结点最优，$a>0$。每个可行可积的原始竞争者都能匹配一个冻结可行对 $w$，使 $aJ_{\mathrm{point}}(w)+c$ 不超过其原始代价。候选原始可行可积且代价不超过同样缩放后的冻结最小值。 |
| 数学结论 | 候选达到该下界，是原始 OCP 的最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.ocp_isOptimal_of_lower_bound`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L138) |
| 适用限制 | 比较对可使用竞争轨迹的终点构造。控制的对应关系及整段执行另证，见[独立下游](LibraryUsage.md#objective-transfer)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-276"></a>

### EVT-276 · 用实际保持段的积分最小值迁移最优性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transferring an actual hold optimum |
| 来源 | [第 7.2.1 节 · 式 (7.17) 与式 (2.17) 的目标比较（项目推论）](Chapter7Coverage.md#objective-transfer) |
| 数学假设 | 已知实际保持段在允许时变松弛时最优。每个可行可积的原始竞争者均有可行且代价可积的保持段提供统一正仿射下界。所选轨迹在原问题可行可积，且代价不超过该下界的最小值。 |
| 数学结论 | 所选轨迹及其常值物理输入为原始 OCP 的最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Program.ocp_isOptimal_of_hold_bound`](../ILeanSafeAutonomyCBF/EventDriven/ObjectiveTransfer.lean#L150) |
| 适用限制 | 前提是 `IsOptimalOn`。仅有冻结点最优不够，见[保持段正例](../Tests/ObjectiveTransfer.lean#L136)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="drift-history"></a>

## 第 7.2.1 节 · 漂移更新与历史重复补偿

<a id="evt-277"></a>

### EVT-277 · 固定基准重构的单步差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One-step change of a reconstructed drift |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 固定漂移基准 $b$ 和样本序列 $d$，$k$ 为已更新次数。 |
| 数学结论 | 从基准重构到第 $k+1$ 次的值等于第 $k$ 次的值加本次样本。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.DriftHistory.rebuild_succ`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L45) |
| 适用限制 | 求和只包含正索引。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-278"></a>

### EVT-278 · 单次增量与固定基准重构等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equivalence of incremental and baseline updates |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 两种更新使用同一初始基准和同一组正索引样本。 |
| 数学结论 | 对任意更新次数，两种修正给出相同漂移值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.DriftHistory.incremental_eq_rebuild`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L50) |
| 适用限制 | 重新执行后需核对事件时刻与样本，不能直接沿用累计方案的序列。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-279"></a>

### EVT-279 · 零填充下的闭合求和表达式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reconstruction with a zero-padded inclusive sum |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 第零项明确给为零。 |
| 数学结论 | 固定基准重构等于基准加上含本次在内的 `driftSum`。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.DriftHistory.rebuild_eq_driftSum`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L57) |
| 适用限制 | 第零项非零时不能直接套用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-280"></a>

### EVT-280 · 重复累计相对单次增量的偏差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Excess drift from adding all previous prefixes |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 相同基准与序列，允许第零项非零。 |
| 数学结论 | 累计方案与单次增量之差等于 $\sum_{i<k}\mathrm{driftSum}(d,i)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.DriftHistory.cumulative_sub_incremental`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L66) |
| 适用限制 | 结论比较相同样本序列，不要求样本同号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-281"></a>

### EVT-281 · 给定次数下累计与重构相同的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality at a prescribed reset index |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 固定相同基准、样本和更新次数。 |
| 数学结论 | 两者相等当且仅当此前所有前缀和的总和为零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.DriftHistory.cumulative_eq_rebuild_iff`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L77) |
| 适用限制 | 某一步抵消不能推出其余步骤相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-282"></a>

### EVT-282 · 所有次数下累计与增量相同的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality of the two recurrences at every index |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 固定同一初始值和无限样本序列。 |
| 数学结论 | 每一步重复累计与增量更新都相同，当且仅当包括第零项在内的所有样本都为零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.DriftHistory.cumulative_eq_incremental_iff`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L82) |
| 适用限制 | 全称结论不能直接从有限条样本推出。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-283"></a>

### EVT-283 · 累计递推对应的模型重置

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reset from the repeated-prefix recurrence |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 旧模型在段末的漂移值和新模型在同步点的漂移值分别等于相邻两项累计值。 |
| 数学结论 | 得到以本次完整前缀和为补偿的 `IsModelReset`。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.DriftHistory.cumulative_reset`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L106) |
| 适用限制 | 重置成立仍可能破坏严格重启，见[反例 160](Assumptions.md#drift-160)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-284"></a>

### EVT-284 · 固定基准重构对应的模型重置

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reset from a fixed baseline |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 段末旧漂移和同步后的新漂移分别匹配相邻两次重构值。 |
| 数学结论 | 在实际重置点，补偿量恰为当前正索引样本。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.DriftHistory.rebuild_reset`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L112) |
| 适用限制 | 对状态依赖漂移，须在两处分别验证取值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-285"></a>

### EVT-285 · 单次增量对应的模型重置

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reset from the latest innovation |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 旧漂移与新漂移在对应状态匹配相邻增量递推值。 |
| 数学结论 | 得到以最新样本为补偿的 `IsModelReset`。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.DriftHistory.incremental_reset`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L117) |
| 适用限制 | 样本是否确为更新前速差需另证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-286"></a>

### EVT-286 · 累计规则下严格速差重启的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict rate restart under repeated corrections |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 已按完整前缀和同步，当前样本为原指令在旧模型上的段末速差，给定新指令、坐标与阈值。 |
| 数学结论 | 逐坐标严格重启当且仅当换指令及增益失配减去全部旧样本和后严格落在速差盒内。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.strict_sum_iff`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L132) |
| 适用限制 | 只刻画速差通道。其他监测量需另验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-287"></a>

### EVT-287 · 单次真实创新后的残余速差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Residual after a single exact innovation |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 重置补偿等于真实系统与旧模型在旧指令下的速差。 |
| 数学结论 | 新速差等于 `resetMismatch`。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.innovation_residual`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L141) |
| 适用限制 | 换指令或改变增益值均可能产生非零残差。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-288"></a>

### EVT-288 · 保留指令且增益作用一致时速差归零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero residual under matching gain contributions |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 使用真实速差校正，指令不变，旧状态与同步状态处的增益对该指令作用相同。 |
| 数学结论 | 新段起点的速差为零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.innovation_zero`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L146) |
| 适用限制 | 增益函数未改并不自动保证两处取值相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-289"></a>

### EVT-289 · 指令切换下单次修正的严格重启

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict restart under a bounded command mismatch |
| 来源 | [第 7.2.1 节 · 式 (7.19)–(7.20) 的历史补偿与重启（项目推论）](Chapter7Coverage.md#drift-history) |
| 数学假设 | 使用真实速差修正，对实际新指令逐坐标核验失配严格小于速差阈值。 |
| 数学结论 | 更新后的每个速差分量严格落在对应阈值内。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.innovation_strict`](../ILeanSafeAutonomyCBF/EventDriven/DriftHistory.lean#L151) |
| 适用限制 | 不能推出给定时长内始终不触界。见[独立下游](LibraryUsage.md#drift-history)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="rate-dwell"></a>

## 第 7.2.1 节 · 事件 2 的时间变化界与驻留时间

<a id="evt-290"></a>

### EVT-290 · 真实与模型速度变化界相加

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Growth of a difference from two temporal bounds |
| 来源 | [第 7.2.1 节 · 算法 1 前的事件 2 驻留下界（项目修正与推论）](Chapter7Coverage.md#rate-dwell) |
| 数学假设 | 两条标量速度读数在闭保持段上相对段首的变化分别受 $P(t-a)$ 和 $Q(t-a)$ 控制。 |
| 数学结论 | 速差具有变化界 $(P+Q)(t-a)$，可用裕量为 $r-\lvert p(a)-q(a)\rvert$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FaceDwell.of_sub_growth`](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean#L31) |
| 适用限制 | 须另证段首裕量为正，允许只相对起点估计。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-291"></a>

### EVT-291 · 正裕量触界迫使增长上界严格为正

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive growth bound at a contact with slack |
| 来源 | [第 7.2.1 节 · 算法 1 前的事件 2 驻留下界（项目修正与推论）](Chapter7Coverage.md#rate-dwell) |
| 数学假设 | 标量面满足 `FaceDwell`，裕量为正，段末不早于段首且读数绝对值达到半径。 |
| 数学结论 | 增长上界 $K>0$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FaceDwell.pos_of_hit`](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean#L41) |
| 适用限制 | 未触界时不保证增长上界严格为正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-292"></a>

### EVT-292 · 零增长坐标在段内保持严格裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | No contact under a nonpositive growth bound |
| 来源 | [第 7.2.1 节 · 算法 1 前的事件 2 驻留下界（项目修正与推论）](Chapter7Coverage.md#rate-dwell) |
| 数学假设 | 标量面有正裕量，`FaceDwell` 给出的增长上界非正。 |
| 数学结论 | 闭段内每个时刻的读数绝对值严格小于半径。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FaceDwell.no_hit_of_nonpos`](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean#L50) |
| 适用限制 | 结论仅限当前坐标与保持段。无需对零作除法。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-293"></a>

### EVT-293 · 以裕量核验单个坐标的驻留时间

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Dwell from a coordinate time budget |
| 来源 | [第 7.2.1 节 · 算法 1 前的事件 2 驻留下界（项目修正与推论）](Chapter7Coverage.md#rate-dwell) |
| 数学假设 | 标量面有正裕量 $\eta$，满足 $\delta K\le\eta$，段末不早于段首且在该面触界。 |
| 数学结论 | 该段历时至少为 $\delta$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FaceDwell.dwell_of_budget`](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean#L58) |
| 适用限制 | 得到正下界还要选择 $\delta>0$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-294"></a>

### EVT-294 · 各坐标独立估计下的三类事件驻留下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common dwell from coordinate-wise budgets |
| 来源 | [第 7.2.1 节 · 算法 1 前的事件 2 驻留下界（项目修正与推论）](Chapter7Coverage.md#rate-dwell) |
| 数学假设 | 初值严格在盒内。对状态误差、速差和位移的每个分量，分别给出变化界及同一时间预算，已知首次分量触界。 |
| 数学结论 | 首次事件与段首的时间差至少为 $\delta$，允许各坐标的增长界不同或为零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.dwell_le_of_faces`](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean#L65) |
| 适用限制 | 仅检查事件 2 不足以控制其他两类先触发的情形。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-295"></a>

### EVT-295 · 沿两条轨迹合成空间与时间常数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Spatial estimates along two Lipschitz paths |
| 来源 | [第 7.2.1 节 · 算法 1 前的事件 2 驻留下界（项目修正与推论）](Chapter7Coverage.md#rate-dwell) |
| 数学假设 | 两条轨迹分别落在相应域内，轨迹常数为 $V_F,V_A$，两个标量读出在各自域上的空间常数为 $L_F,L_A$。 |
| 数学结论 | 读数之差在给定时间集上的 Lipschitz 常数可取 $L_F V_F+L_A V_A$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.sub_lipschitz_of_paths`](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean#L84) |
| 适用限制 | 不要求域相同，未断言此和是最小常数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-296"></a>

### EVT-296 · 从共同解速度界推出事件 2 的时间变化界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Time Lipschitz bound for the observed velocity error |
| 来源 | [第 7.2.1 节 · 算法 1 前的事件 2 驻留下界（项目修正与推论）](Chapter7Coverage.md#rate-dwell) |
| 数学假设 | 闭段共同解使用同一常值输入，两条轨迹落在各自域内。给定投影速度的空间 Lipschitz 常数和两侧速度范数上界。 |
| 数学结论 | 实际速差分量沿时间的 Lipschitz 常数可取 $K=L_F V_F+L_A V_A$。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.IsJointRunOn.rate_lipschitzOnWith`](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean#L106) |
| 适用限制 | 常数须针对选定分量。不能跨越重置或任意输入切换直接使用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-297"></a>

### EVT-297 · 事件 2 的空间估计与实际段首裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Rate face with the actual post-reset margin |
| 来源 | [第 7.2.1 节 · 算法 1 前的事件 2 驻留下界（项目修正与推论）](Chapter7Coverage.md#rate-dwell) |
| 数学假设 | 同一闭保持段内固定输入，两侧满足状态域、投影速度空间界和速度范数界。 |
| 数学结论 | 给出速差 $d$ 的 `FaceDwell` 证书，裕量为 $r-\lvert d(a)\rvert$，增长界为 $K$。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.IsJointRunOn.rate_face`](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean#L125) |
| 适用限制 | 未假定裕量为正。状态同步不保证速差归零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-298"></a>

### EVT-298 · 严格内点至事件 2 触界的正驻留下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive dwell until a velocity-error contact |
| 来源 | [第 7.2.1 节 · 算法 1 前的事件 2 驻留下界（项目修正与推论）](Chapter7Coverage.md#rate-dwell) |
| 数学假设 | 满足共同解、状态域、空间与速度界。段首速差绝对值严格小于半径，且该分量在闭段末触界。 |
| 数学结论 | 证明 $K>0$ 且 $0<(r-\lvert d(a)\rvert)/K\le b-a$。 |
| Lean 声明 | [`SafeAutonomyCBF.ModelMatching.IsJointRunOn.rate_dwell_le`](../ILeanSafeAutonomyCBF/EventDriven/RateDwell.lean#L137) |
| 适用限制 | 跨段排除 Zeno 另需统一正下界或可发散的下界和。见[非零初值下游](LibraryUsage.md#rate-dwell)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sample-guard"></a>

## 第 7.2.1 节 · 提前触发与采样间监测安全

<a id="evt-299"></a>

### EVT-299 · 严格提前阈值与裕量预算

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict early threshold and margin budget |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 读数 $m$、半径 $r$、误差 $d$、增长率 $L$、采样间隔 $\Delta$ 和响应时间 $\tau$ 为实数。 |
| 数学结论 | 严格通过提前阈值等价于 $\lvert m\rvert+d+L(\Delta+\tau)<r$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.lt_earlyThreshold_iff`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L30) |
| 适用限制 | 代数等价。监测解释另需各界非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-300"></a>

### EVT-300 · 闭提前阈值与裕量预算

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed early threshold and margin budget |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 对同一组实参数使用非严格比较。 |
| 数学结论 | 通过闭阈值等价于 $\lvert m\rvert+d+L(\Delta+\tau)\le r$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.le_earlyThreshold_iff`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L36) |
| 适用限制 | 允许触界，不能直接保证速差严格在界内。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-301"></a>

### EVT-301 · 存在严格可接受读数的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonempty strict acceptance region |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 给定半径与三项预留量。 |
| 数学结论 | 存在严格通过的实数读数当且仅当 $d+L(\Delta+\tau)<r$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.exists_lt_earlyThreshold_iff`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L43) |
| 适用限制 | 零读数是充分性见证。未断言系统能实现该读数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-302"></a>

### EVT-302 · 严格判据蕴含闭判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict acceptance implies closed acceptance |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 同一标量采样证书的所有授权读数均满足严格阈值。 |
| 数学结论 | 这些读数也满足闭阈值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SampleGuard.Strict.closed`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L79) |
| 适用限制 | 反向在等号处失效。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-303"></a>

### EVT-303 · 由读数控制真实幅值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | True magnitude from an authorizing reading |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 授权样本与目标时刻均在有效域中，$s\le t$ 且 $t-s\le\Delta+\tau$。证书给出测量误差和时间变化界。 |
| 数学结论 | $\lvert f(t)\rvert\le\lvert m(s)\rvert+d+L(\Delta+\tau)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SampleGuard.magnitude`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L84) |
| 适用限制 | 只对本次保持段内满足时限的样本成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-304"></a>

### EVT-304 · 闭阈值保证采样间闭界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed bound between checks |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 实际时间域由合格样本覆盖，所有授权样本通过闭判据。 |
| 数学结论 | 域中每点的真实幅值均至多为 $r$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SampleGuard.Closed.within`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L94) |
| 适用限制 | 取等时允许真实信号触界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-305"></a>

### EVT-305 · 严格阈值保证采样间严格内点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict interior between checks |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 实际时间域由合格样本覆盖，所有授权样本通过严格判据。 |
| 数学结论 | 域中每点的真实幅值均严格小于 $r$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SampleGuard.Strict.inside`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L99) |
| 适用限制 | 响应期也要在覆盖域内。单个读数仅在规定窗口内有效。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-306"></a>

### EVT-306 · 闭保持段必须有段首样本

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Fresh sample at the start of a hold |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 非空闭段 $[a,b]$ 具备采样证书。 |
| 数学结论 | 段首 $a$ 属于授权样本集。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SampleGuard.fresh`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L105) |
| 适用限制 | 同一时刻的新旧指令可能给出不同速差，仍需验证读数的对象。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-307"></a>

### EVT-307 · 逐坐标速差严格受限

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict velocity error for every coordinate |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 三类监测量满足 `Monitor.Sampled`，目标时刻在监测域中。 |
| 数学结论 | 每个速差分量的绝对值严格小于其半径。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.Sampled.rate_strict`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L124) |
| 适用限制 | 使用新指令时需重新建立该证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-308"></a>

### EVT-308 · 采样证书恢复三类连续监测界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuous monitor bounds from sampled evidence |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 各坐标分别有采样证书。状态误差及模型位移用闭判据，速差用严格判据。 |
| 数学结论 | 任一覆盖时刻均满足 `Monitor.Within`。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Monitor.Sampled.within`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L131) |
| 适用限制 | 不推导精确首次触界时间。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-309"></a>

### EVT-309 · 提前触发下的一阶保持段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-order hold safety with early triggering |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 具有鲁棒包络、非负鲁棒行、增益零点、中心匹配、真实输出一阶相对阶、状态域、初始安全、共同解和覆盖实际闭段的采样证书。 |
| 数学结论 | 切换生效前及生效端点，真实安全函数和旧输入对应的真实 CBF 行均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Bound.sampled_on_hold`](../ILeanSafeAutonomyCBF/EventDriven/SampleGuard.lean#L150) |
| 适用限制 | 一阶定理 7.1 的充分条件。未推出后继可行性或全时安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-310"></a>

### EVT-310 · 两个传感读数的差值误差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Sensor error for a difference |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 两个标量的测量误差分别至多为 $d_x,d_y$。 |
| 数学结论 | 真实差值和读数差值之间的绝对误差至多为 $d_x+d_y$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.difference_noise`](../ILeanSafeAutonomyCBF/EventDriven/SampleWindow.lean#L29) |
| 适用限制 | 不要求统计独立。只控制相应差值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-311"></a>

### EVT-311 · 独立区间不确定性下严格提前阈值的充要性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact robust threshold for independent intervals |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 四个界非负，允许真值 $z$ 与后续值 $w$ 在 $\lvert z-m\rvert\le d$、$\lvert w-z\rvert\le L(\Delta+\tau)$ 内任意变化。 |
| 数学结论 | 严格通过提前阈值当且仅当每组允许的 $z,w$ 都满足 $\lvert w\rvert<r$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.earlyThreshold_robust_iff`](../ILeanSafeAutonomyCBF/EventDriven/SampleWindow.lean#L36) |
| 适用限制 | 极端误差与增量可同向取满。对有额外动力学约束的具体系统只用充分方向。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-312"></a>

### EVT-312 · 闭判据在较短窗口内保留严格裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict slack before the age limit |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 闭判据成立，$L>0$，存在同域授权样本满足 $0\le t-s<\Delta+\tau$。 |
| 数学结论 | 真实幅值严格小于 $r$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SampleGuard.Closed.inside_of_recent`](../ILeanSafeAutonomyCBF/EventDriven/SampleWindow.lean#L60) |
| 适用限制 | 时限取满或零增长时不能仅凭该推论提升为严格界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-313"></a>

### EVT-313 · 从检查时刻覆盖到响应终点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Schedule coverage through the response |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 严格递增的时钟在前 $N+1$ 个间隔的步长至多为 $\Delta$，切换在第 $N+1$ 次检查时刻至其后 $\tau$ 内生效。 |
| 数学结论 | 从第 0 次检查到切换端点，每一时刻都可找到第 0 至 $N$ 次中的同刻或更早样本，其年龄至多为 $\Delta+\tau$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SampleGuard.cover_through_response`](../ILeanSafeAutonomyCBF/EventDriven/SampleWindow.lean#L72) |
| 适用限制 | 按零起算。未要求告警样本再次授权，也未假定无限时域覆盖。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-314"></a>

### EVT-314 · 有限采样序列的严格监测证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict guard from a finite checking schedule |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 满足上述步长与响应界，采样间隔上界和误差界非负，真实信号在闭段上具有时间 Lipschitz 界，前 $N+1$ 个样本误差受限且严格通过。 |
| 数学结论 | 按 `SampleGuard.of_schedule` 构造的采样证书满足严格判据。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SampleGuard.strict_of_schedule`](../ILeanSafeAutonomyCBF/EventDriven/SampleWindow.lean#L115) |
| 适用限制 | 对下一次检查是否告警不作推断，实际切换时刻需独立核实。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-315"></a>

### EVT-315 · 段首测量与触发面增长界构造短段证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Short hold from one reading and a face bound |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 给定触发面相对段首的时间变化界，非负时间参数和增长率，段长至多为 $\Delta+\tau$，首读数在误差界内且严格通过。 |
| 数学结论 | 存在覆盖该闭段的严格采样证书。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.FaceDwell.sampled_strict`](../ILeanSafeAutonomyCBF/EventDriven/SampleWindow.lean#L130) |
| 适用限制 | 只用段首样本。延长保持需补充后续覆盖。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-316"></a>

### EVT-316 · 重置和换输入后的速差读数修正

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Velocity reading after reset and command change |
| 来源 | [第 7.2.1 节 · 算法 1 与备注 7.2（项目补充条件）](Chapter7Coverage.md#sample-guard) |
| 数学假设 | 状态同步、漂移修正 $\delta$ 与输入失配 $J$ 已知。旧速差读数误差受限，修正读数严格通过，新段有相应增长界且不超过窗口。 |
| 数学结论 | 使用 $m-c(\delta)+c(J)$ 保留原误差界，构造新速差的严格采样证书。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsModelReset.sampled_rate`](../ILeanSafeAutonomyCBF/EventDriven/SampleWindow.lean#L158) |
| 适用限制 | 要求同一切换时刻且修正量准确。失配估计有误差时需另计，见[重启样例](LibraryUsage.md#sample-guard)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="highest-tower"></a>

## 第 7.2.2 节 · 规范递推层与严格改善条件

<a id="evt-317"></a>

### EVT-317 · 相对阶下的迭代 Lie 括号恒等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Iterated bracket identity under local relative degree |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | 控制仿射系统在 $D$ 上具有相对阶 $m$，$x\in\operatorname{int}D$，$b,f,g$ 在 $x$ 处为 $C^m$，$i+j<m$。 |
| 数学结论 | 令 $V_0=g(\cdot)u$、$V_{j+1}=[V_j,f]$，则 $D(L_f^i b)(x)V_j(x)=L_gL_f^{i+j}b(x)u$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.bracket_identity`](../ILeanSafeAutonomyCBF/Dynamics/DegreeBracket.lean#L54) |
| 适用限制 | 输入方向固定，漂移置于括号右侧。消去低阶项需要邻域恒等式。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-318"></a>

### EVT-318 · 局部相对阶推出输出微分非零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Regular output from relative degree in a neighborhood |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | 相对阶在域 $D$ 上成立，所考察点是内点，输出、漂移和增益在该点为 $C^m$。 |
| 数学结论 | 任意正阶 $m$ 均有 $Db(x)\ne0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.HasRelativeDegreeOn.output_regular`](../ILeanSafeAutonomyCBF/Dynamics/DegreeBracket.lean#L84) |
| 适用限制 | 仅在单点域核实结构相对阶不能套用，见[临界点](../Tests/TowerCritical.lean#L119)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-319"></a>

### EVT-319 · 末个误差分量与最高导数注入一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Last slot and highest derivative injection |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | 误差向量包含 $m>0$ 个导数阶次。 |
| 数学结论 | 向编号 $m-1$ 的位置注入向量，得到 `injectLast` 所用线性映射。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.injectError_last`](../ILeanSafeAutonomyCBF/EventDriven/HighestTower.lean#L34) |
| 适用限制 | 位置从 0 起算，最高阶导数是独立的速度输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-320"></a>

### EVT-320 · 漂移向量中的误差移位

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Drift shift of an error increment |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | $j+1<m$，只改变第 $j+1$ 阶误差。 |
| 数学结论 | 漂移向量只在编号 $j$ 的误差分量增加同一向量。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.driftVec_add_injectError`](../ILeanSafeAutonomyCBF/EventDriven/HighestTower.lean#L46) |
| 适用限制 | 保持模型状态固定。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-321"></a>

### EVT-321 · 规范层与后续误差分量无关

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Independence from later error slots |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | 规范漂移递推层 $H_i$，$i<j<m$。 |
| 数学结论 | 独立平移第 $j$ 阶误差不改变 $H_i$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.tower_add_later`](../ILeanSafeAutonomyCBF/EventDriven/HighestTower.lean#L68) |
| 适用限制 | 函数恒等式本身不证明实际递推与漂移递推一致。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-322"></a>

### EVT-322 · 规范后继层对新误差的仿射依赖

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine dependence on the next error slot |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | $i+1<m$，以 $J_i$ 表示向第 $i$ 阶误差分量注入增量。 |
| 数学结论 | $H_{i+1}(z+J_{i+1}d)=H_{i+1}(z)+DH_i(z)J_i d$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.tower_add_next`](../ILeanSafeAutonomyCBF/EventDriven/HighestTower.lean#L94) |
| 适用限制 | 只改变新出现的误差分量。按实际微分解释时要验证可微性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-323"></a>

### EVT-323 · 规范递推层的对角偏微分

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Diagonal partials of the drift tower |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | $i<m$，规范第 0 至第 $i$ 层在给定误差数据 $z$ 处可微。 |
| 数学结论 | $DH_i(z)\circ J_i=Db(y+e_0)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.tower_partial`](../ILeanSafeAutonomyCBF/EventDriven/HighestTower.lean#L104) |
| 适用限制 | 对重建状态求值，不能直接以模型状态代替。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-324"></a>

### EVT-324 · 局部规范递推确定最高阶系数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Highest coefficient from local tower agreement |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | $m>0$，规范各层在该点可微，候选末个受约束层在该点的邻域内等于规范层。 |
| 数学结论 | 最高阶误差导数的系数等于 $Db(y+e_0)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.highest_eq_of_local_tower`](../ILeanSafeAutonomyCBF/EventDriven/HighestTower.lean#L124) |
| 适用限制 | 要求在误差变量可独立变化的邻域内相等。仅沿解相等不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-325"></a>

### EVT-325 · 规范层的最高阶误差系数公式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Highest coefficient of canonical levels |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | 每个受约束层均作为函数等于相应规范层，$m>0$，各层在给定点可微。 |
| 数学结论 | `HighData.highest` 为重建状态处的安全函数微分。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.highest_eq_of_tower`](../ILeanSafeAutonomyCBF/EventDriven/HighestTower.lean#L132) |
| 适用限制 | 尚未断言微分非零。输入列和低层消项另验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-326"></a>

### EVT-326 · 由输出正则性保证最高阶系数非零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonzero highest coefficient from output regularity |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | 各受约束层为可微规范层，阶数为正，重建状态处的输出微分非零。 |
| 数学结论 | 最高阶误差导数的线性系数非零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.highest_ne_zero_of_tower`](../ILeanSafeAutonomyCBF/EventDriven/HighestTower.lean#L141) |
| 适用限制 | 系数非零与实际误差导数非零是两项不同性质。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-327"></a>

### EVT-327 · 实际轨迹上的规范系数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Canonical coefficient along a physical trace |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | 正阶可微规范层，代入时间域内的真实轨迹、模型轨迹与误差导数数据。 |
| 数学结论 | 最高阶系数等于真实状态 $x(t)$ 处的 $Db$，允许非零状态误差。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.highest_at_jet`](../ILeanSafeAutonomyCBF/EventDriven/TowerSafety.lean#L21) |
| 适用限制 | 等式本身不含输入可行性或安全性结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-328"></a>

### EVT-328 · 由邻域相对阶保证规范系数非零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonzero tower coefficient from local relative degree |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | 可微规范层。重建状态是相对阶域内点，仿射系统的漂移、增益及输出在该点为 $C^m$。 |
| 数学结论 | 由迭代括号恒等式推出最高阶误差系数非零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.highest_ne_zero_of_degree`](../ILeanSafeAutonomyCBF/EventDriven/TowerSafety.lean#L30) |
| 适用限制 | 提供相对阶证据的系统可与自适应模型不同。非规范层不能只凭相对阶使用本结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-329"></a>

### EVT-329 · 规范层的一段安全与真实输出微分判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One-hold safety with a physical differential test |
| 来源 | [第 7.2.2 节 · 定理 7.2 的严格改善条件（项目补充定理）](Chapter7Coverage.md#highest-tower) |
| 数学假设 | 满足 EVT-097 的共同解、驻域、鲁棒界、初值、监测与增益条件，规范层与实际低层递推一致，半开段上逐点满足鲁棒行严格正或 $Db(x(t))\ne0$。 |
| 数学结论 | 在整个闭保持段上，真实输出、所有受约束层和末行均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighBound.on_hold_of_tower`](../ILeanSafeAutonomyCBF/EventDriven/TowerSafety.lean#L44) |
| 适用限制 | 保持非负鲁棒行条件。未从规范表达式直接推出低层一致性或后继指令可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="sign-restart"></a>

## 第 7.2.3 节 · 第七类事件的触零重启

<a id="evt-330"></a>

### EVT-330 · 外侧监测的首次触零

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First zero in armed mode |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 列 $c$ 在闭段 $[a,b]$ 连续，$\eta>0$ 且 $\lvert c(a)\rvert\ge\eta$。 |
| 数学结论 | 派生信号的首次三值符号变化等价于物理列的首次触零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignBand.first_zero`](../ILeanSafeAutonomyCBF/EventDriven/SignBand.lean#L43) |
| 适用限制 | 等于带宽时也采用原列。模式在本段固定。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-331"></a>

### EVT-331 · 带内模式的闭阈值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed threshold in protected mode |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | $\lvert c(a)\rvert<\eta$。 |
| 数学结论 | 派生信号相对起点的三值符号发生变化当且仅当 $\lvert c(t)\rvert\ge\eta$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignBand.changed_iff`](../ILeanSafeAutonomyCBF/EventDriven/SignBand.lean#L50) |
| 适用限制 | 允许物理列在带内经过零点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-332"></a>

### EVT-332 · 连续列的首次触边

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First edge of a continuous column |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 带内起步，列在闭段上连续。 |
| 数学结论 | 首次派生符号变化等价于首次达到 $\lvert c(t)\rvert=\eta$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignBand.first_edge`](../ILeanSafeAutonomyCBF/EventDriven/SignBand.lean#L63) |
| 适用限制 | 包含恰好相切的情形，不要求越出迟滞带。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-333"></a>

### EVT-333 · 触边后恢复符号监测

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Rearming after edge contact |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 连续列从带内首达边缘，新列在重置时保持原列的绝对值。 |
| 数学结论 | 重置后的派生信号等于新物理列。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignBand.restart`](../ILeanSafeAutonomyCBF/EventDriven/SignBand.lean#L74) |
| 适用限制 | 幅值保持是充分条件，模型或输入方向变更后须复核。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-334"></a>

### EVT-334 · 提前截断的闭带界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed band on a preempted hold |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 连续列从带内起步，开段内无该列的派生符号变化。 |
| 数学结论 | 整个闭段有 $\lvert c(t)\rvert\le\eta$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignBand.within`](../ILeanSafeAutonomyCBF/EventDriven/SignBand.lean#L82) |
| 适用限制 | 允许其他事件提前或同时触发。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-335"></a>

### EVT-335 · 带内输入项的双端下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Two-sided bound on the input contribution |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 满足闭带界定理的初值、连续性和开段条件，$u$ 为任意实数。 |
| 数学结论 | 整个闭段有 $c(t)u\ge-\eta\lvert u\rvert$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignBand.cost`](../ILeanSafeAutonomyCBF/EventDriven/SignBand.lean#L91) |
| 适用限制 | 给出实际路径的单项下界，全搜索域证书仍需另验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-336"></a>

### EVT-336 · 含零起步的七类事件首达

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Well-posed race with band guards |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 坐标、邻居及列族有限，双方监测量在给定半轴上正则且严格起步，列连续，带宽为正。 |
| 数学结论 | 采用派生列的七类竞争有首次事件或永久静默。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignBand.seven_next`](../ILeanSafeAutonomyCBF/EventDriven/SignBand.lean#L101) |
| 适用限制 | 没有保证一定存在后继事件或新的可行控制。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-337"></a>

### EVT-337 · 迟滞列的共同驻留证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common dwell certificate for band guards |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 各列连续且相对起点增长率有共同上界 $L$，$\rho\le\eta$，带内起步的剩余距离至少为 $\rho$。 |
| 数学结论 | 派生信号族满足 `ColumnDwell`，裕量为 $\rho$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.SignBand.columnDwell`](../ILeanSafeAutonomyCBF/EventDriven/SignBand.lean#L111) |
| 适用限制 | 用于正驻留时还需 $\rho,L>0$，并检查其他六类事件的裕量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-338"></a>

### EVT-338 · 选择列后的七类事件首达

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First event with selected columns |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 有限坐标、邻居及保留列，双方监测正则且严格起步。保留列连续且起点非零。 |
| 数学结论 | 只检查保留列的符号时，七类竞争有首次事件或永久静默。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.selected_next`](../ILeanSafeAutonomyCBF/EventDriven/SignSafety.lean#L29) |
| 适用限制 | 可略去的仅为符号测试，安全约束独立检查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-339"></a>

### EVT-339 · 空列族保留全部物理监测

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical guards under empty selection |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 监测的符号列集合为空。 |
| 数学结论 | 事件谓词恰为邻居盒面与自车盒面的竞争。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.seven_empty`](../ILeanSafeAutonomyCBF/EventDriven/SignSafety.lean#L38) |
| 适用限制 | 自车仍参与，未删除任何控制变量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-340"></a>

### EVT-340 · 替换符号监测后的闭段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closed-hold safety with replacement guards |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 有邻居，坐标有限，每对有完整一阶保持证书，共同自车、共同指令、监测拆分、初值安全及给定信号下的全局首次事件。 |
| 数学结论 | 闭段上每对安全输出和用该段指令计算的物理 CBF 残差非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.watched_hold`](../ILeanSafeAutonomyCBF/EventDriven/SignSafety.lean#L50) |
| 适用限制 | 所有输入列在全搜索域上的上下界都要保留。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-341"></a>

### EVT-341 · 永久静默时的共同保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Permanent hold with silent guards |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 同一物理自车和输入，所有对具备半轴上的完整一阶证书、监测拆分、安全初值，七类事件永久静默。 |
| 数学结论 | 半轴上每对安全，且对同一指令具有联合运行证据。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.watched_forever`](../ILeanSafeAutonomyCBF/EventDriven/SignSafety.lean#L65) |
| 适用限制 | 没有从有限段推出半轴解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-342"></a>

### EVT-342 · 逐段选择监测列的全时安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety with a time-varying watched set |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 每段共用指令并保留完整一阶证书，双方盒面与所选列有正裕量及增长界，首达时钟满足驻留下界和发散，初始安全。 |
| 数学结论 | 公共时钟覆盖起点起的半轴，每对真实输出全时非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.selected_low`](../ILeanSafeAutonomyCBF/EventDriven/SignSafety.lean#L113) |
| 适用限制 | 逐段可重新选择空集或非空集。仍以给定执行与证书为前提。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-343"></a>

### EVT-343 · 迟滞监测的多段安全与时间覆盖

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety and coverage with hysteretic monitoring |
| 来源 | [第 7.2.3 节 · 第七类事件的触零重启（项目补充定理）](Chapter7Coverage.md#sign-restart) |
| 数学假设 | 完整一阶证书、共同控制、监测拆分、安全初值和首次事件时钟。物理列连续且增长受控，盒面、带宽和带内剩余距离满足逐段正裕量，驻留下界之和发散。 |
| 数学结论 | 派生列规则下公共时钟覆盖整个未来半轴，每对真实安全输出均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.band_low`](../ILeanSafeAutonomyCBF/EventDriven/SignSafety.lean#L125) |
| 适用限制 | 每次更新重验带内距离和鲁棒行。未证明后继优化问题可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="shared-ego"></a>

## 第 7.2.3 节 · 高阶证书与共同自车

<a id="evt-344"></a>

### EVT-344 · 由任一邻居还原自车状态

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reconstruction from a single neighbor |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 在同一时间域 $I$ 上有 $d_i=z-y_i$，并指定邻居 $i$。 |
| 数学结论 | 逐点有 $d_i+y_i=z$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsRelativeOn.reconstruct`](../ILeanSafeAutonomyCBF/EventDriven/Compatibility.lean#L38) |
| 适用限制 | 使用同一参考系，距离偏置须先还原。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-345"></a>

### EVT-345 · 共享自车推出重构一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pairwise agreement from a shared ego |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 每条相对状态轨迹由同一自车轨迹和本对邻居生成。 |
| 数学结论 | 任意两对在 $I$ 上重构的自车状态相同。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsRelativeOn.consistent`](../ILeanSafeAutonomyCBF/EventDriven/Compatibility.lean#L43) |
| 适用限制 | 相容性只涉及给定时间域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-346"></a>

### EVT-346 · 由一致数据构造共同投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Construction from consistent observations |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 所有重构值逐时一致，固定一个邻居 $j$。 |
| 数学结论 | 取 $z=d_j+y_j$ 可同时还原全部相对轨迹。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.ConsistentOn.relative`](../ILeanSafeAutonomyCBF/EventDriven/Compatibility.lean#L47) |
| 适用限制 | 尚需单独验证指定动力学。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-347"></a>

### EVT-347 · 共同自车轨迹存在的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a shared ego trajectory |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 相对状态和邻车状态取值于同一加法交换群，时间域为 $I$。 |
| 数学结论 | 存在 $z$ 使所有 $d_i=z-y_i$，当且仅当所有 $d_i+y_i$ 逐时相同。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.exists_relative_iff`](../ILeanSafeAutonomyCBF/EventDriven/Compatibility.lean#L52) |
| 适用限制 | 空邻居族时存在性真，但不能据此推出唯一性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-348"></a>

### EVT-348 · 观测域上重构的唯一性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniqueness on the observation domain |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 邻居族非空，两条自车轨迹均还原同一批相对数据。 |
| 数学结论 | 两条轨迹在 $I$ 上相等。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.IsRelativeOn.unique`](../ILeanSafeAutonomyCBF/EventDriven/Compatibility.lean#L61) |
| 适用限制 | 不约束域外取值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-349"></a>

### EVT-349 · 位置与速度的分量相容判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Componentwise compatibility of relative states |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 状态取值于两个加法交换群的直积。 |
| 数学结论 | 共同自车存在当且仅当两分量各自的重构逐时一致。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.exists_relative_prod_iff`](../ILeanSafeAutonomyCBF/EventDriven/Compatibility.lean#L67) |
| 适用限制 | 位置相同仍可能速度冲突，分量关系还需符合动力学。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-350"></a>

### EVT-350 · 共享自车满足指定动力学的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Shared solution under a prescribed vector field |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 给定时间域、时变向量场和固定邻居 $j$，状态空间为实赋范空间。 |
| 数学结论 | 存在相容且满足方程的自车轨迹，当且仅当重构一致且第 $j$ 对反推轨迹满足该方程。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.exists_relative_solution_iff`](../ILeanSafeAutonomyCBF/EventDriven/Compatibility.lean#L84) |
| 适用限制 | 导数在所给域内计算。邻居的动力学需另验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-351"></a>

### EVT-351 · 完整列与自车列之差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Peer contribution to a projected column |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 高阶模型的该输入方向等于真实成对方向 $(v,w)$ 经线性映射 $Q$ 后的值。 |
| 数学结论 | 完整列减去自车单独贡献，恰为邻车经投影后的贡献。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.col_sub_ego`](../ILeanSafeAutonomyCBF/EventDriven/PairColumn.lean#L32) |
| 适用限制 | 在同一个模型状态和误差数据上求值，按微分解释需可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-352"></a>

### EVT-352 · 投影后可忽略邻车贡献的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact test for dropping the peer contribution |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 给定投影后的模型方向与最后受约束层微分。 |
| 数学结论 | 完整列等于自车列当且仅当邻车方向贡献为零。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.col_eq_ego_iff`](../ILeanSafeAutonomyCBF/EventDriven/PairColumn.lean#L42) |
| 适用限制 | 非零方向也可能在微分的核中。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-353"></a>

### EVT-353 · 邻车输入方向为零时完整列等于自车列

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Ego-only column for an unactuated peer |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 物理方向经过给定线性映射得到模型方向，且邻车方向为零。 |
| 数学结论 | 完整列等于自车列。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.col_eq_ego_of_peer_zero`](../ILeanSafeAutonomyCBF/EventDriven/PairColumn.lean#L47) |
| 适用限制 | 充分条件，未要求全系统对所有指令都解耦。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-354"></a>

### EVT-354 · 直接成对坐标的列相等判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Column identity in direct pair coordinates |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 高阶证书直接使用成对状态，在同一误差数据上分解模型输入方向。 |
| 数学结论 | 完整列与自车列相等当且仅当末个受约束层微分消去邻车分量。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.pair_col_eq_ego_iff`](../ILeanSafeAutonomyCBF/EventDriven/PairColumn.lean#L54) |
| 适用限制 | 结论是逐点逐列的，推广到搜索域须逐点验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-355"></a>

### EVT-355 · 相对坐标中的输入系数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Input column in relative coordinates |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 模型输入方向为自车方向与邻车方向之差 $v-w$。 |
| 数学结论 | 相对列为同一层微分沿 $v$ 和 $w$ 的贡献之差。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighData.relative_col`](../ILeanSafeAutonomyCBF/EventDriven/PairColumn.lean#L63) |
| 适用限制 | 平移偏置须为常量，或另行处理其导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-356"></a>

### EVT-356 · 统一物理投影下的高阶安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order safety under a common physical projection |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 每对高阶证书有共同指令和给定的自车、邻车投影，逐对初始层非负、层可传递，监测和所选列满足正驻留估计、首达和下界和发散条件。 |
| 数学结论 | 公共时钟覆盖未来半轴，所有投影后的安全输出非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.seven_high`](../ILeanSafeAutonomyCBF/EventDriven/HighNetwork.lean#L32) |
| 适用限制 | 依赖给定投影的物理含义及给定执行。允许各对阶次不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-357"></a>

### EVT-357 · 存在相容且安全的高阶物理执行的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of a safe reconstructed ego execution |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 给定共同指令的全部高阶证书、初值、层传递和首达覆盖条件，指定邻车轨迹、固定偏置、物理自车向量场与参考邻居。 |
| 数学结论 | 存在逐段满足动力学、投影一致且全时安全的自车轨迹，当且仅当加回偏置后重构一致且参考重构逐段满足相同指令下的动力学。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.relative_high_iff`](../ILeanSafeAutonomyCBF/EventDriven/HighNetwork.lean#L74) |
| 适用限制 | 所列证书是等价式两侧的共同前提。未证明任意安全系统必有此证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-358"></a>

### EVT-358 · 高阶成对监测触界的分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Decomposition of high-order pair contacts |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 自车与邻车有相同的监测阶数，坐标取不交并。 |
| 数学结论 | 成对触界等价于任意一方触界，包括任一受监测导数。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.pair_hit`](../ILeanSafeAutonomyCBF/EventDriven/HighPair.lean#L29) |
| 适用限制 | 允许并列触发。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-359"></a>

### EVT-359 · 高阶成对监测的共同驻留证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common dwell bounds for high-order pairs |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 双方各阶监测在同一保持段有相同裕量和增长界。 |
| 数学结论 | 合并后仍满足同一组驻留条件。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.HighMonitor.pair_dwell`](../ILeanSafeAutonomyCBF/EventDriven/HighPair.lean#L35) |
| 适用限制 | 用于正时间下界时还需两参数严格正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-360"></a>

### EVT-360 · 高阶七类事件的成对竞争表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order seven-event race |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 邻居非空，自车监测共用，各对采用同阶监测。 |
| 数学结论 | 七类事件等价于所有成对盒面与符号事件的竞争。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.highSeven_eq_race`](../ILeanSafeAutonomyCBF/EventDriven/HighPair.lean#L55) |
| 适用限制 | 无邻车时仍须保留自车事件，不能直接套用此改写。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-361"></a>

### EVT-361 · 直接成对坐标下的高阶多智能体安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order safety for physical pair coordinates |
| 来源 | [第 7.2.3 节 · 高阶证书与共同自车（项目补充定理）](Chapter7Coverage.md#shared-ego) |
| 数学假设 | 非空邻居族和有限坐标，同阶高阶证书共用自车轨迹、指令及监测。首段各层非负、逐段层传递，全部盒面及完整列满足正驻留条件，七类首达且驻留下界之和发散。 |
| 数学结论 | 公共时钟覆盖未来半轴，自车与每位邻居的真实安全输出均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.seven_high_pair`](../ILeanSafeAutonomyCBF/EventDriven/HighPair.lean#L75) |
| 适用限制 | 监测完整输入列，允许输入作用于邻车。未证明后继优化可行性或邻车之间的安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="gap-jump"></a>

## 第 7.3 节 · 扰动路径与切换层传递

<a id="evt-362"></a>

### EVT-362 · 物理车距变化率的段内导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative of the physical gap rate |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 扰动与车速在域内有导数见证及绝对值界，前车速度恒定。 |
| 数学结论 | 式 (7.33) 给出 $q'=\sigma_2'-v'$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.RegularRate.deriv`](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean#L39) |
| 适用限制 | 端点用限制域导数，见证可依段而定。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-363"></a>

### EVT-363 · 单段物理速率连续性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of the physical gap rate |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 给定同段扰动和车速的 `RegularRate` 证书。 |
| 数学结论 | 物理速率在该域连续。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.RegularRate.continuous`](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean#L43) |
| 适用限制 | 两段的端点值是否一致须另核对。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-364"></a>

### EVT-364 · 闭段物理速率的增长界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Growth bound for the physical gap rate |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 同一闭段上扰动和车速的导数分别受 $L_\sigma,L_v$ 控制，$s\le t$ 均在段内。 |
| 数学结论 | 速率改变量的绝对值不超过 $(L_\sigma+L_v)(t-s)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.RegularRate.change`](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean#L47) |
| 适用限制 | 不跨越跳变，不能仅凭幅值界推出。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-365"></a>

### EVT-365 · 由误差读数还原真实速率

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reconstruction of the rate from the error channel |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 实际误差速率满足 `TracksRate` 的逐点关系。 |
| 数学结论 | 模型速率加误差速率等于 $\sigma_2+v_p-v$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.TracksRate.rate`](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean#L62) |
| 适用限制 | 允许物理与名义速度不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-366"></a>

### EVT-366 · 段内二阶导数与物理加速度一致

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Agreement of the reconstructed gap acceleration |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 同域有 `RegularRate`、保持动力学及读数一致性，所考察点具有 `UniqueDiffWithinAt`。 |
| 数学结论 | 模型二阶项加误差加速度等于 $\sigma_2'-v'$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.RegularRate.second`](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean#L69) |
| 适用限制 | 单点时域不能任意认定导数唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-367"></a>

### EVT-367 · 连续路径下的第一层传递

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-layer transfer with shared path values |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 两相邻闭段均跟踪同一扰动和车速，前车速度相同，物理余量在公共端点相同。 |
| 数学结论 | 两侧速率相等，恒等增益下的第一层也相等。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.TracksRate.link`](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean#L79) |
| 适用限制 | 不要求两侧加速度相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-368"></a>

### EVT-368 · 五个监测通道的段内导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivatives of the five monitoring signals |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 有保持动力学和误差加速度的段内导数见证。 |
| 数学结论 | 给出每个监测信号的 `monitorSlope` 导数。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Follows.slope`](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean#L96) |
| 适用限制 | 最后一个通道需要独立的导数信息。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-369"></a>

### EVT-369 · 从通道导数推得监测增长界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Monitoring growth from slope bounds |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 同一闭段满足保持方程、误差加速度可微且五个通道各有导数绝对值界，$s\le t$ 均在段内。 |
| 数学结论 | 每个通道的变化量绝对值不超过其斜率上界乘以时间差。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Follows.change`](../ILeanSafeAutonomyCBF/EventDriven/GapRegular.lean#L106) |
| 适用限制 | 还要给起始裕量才能构成采样证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-370"></a>

### EVT-370 · 切换时的物理速率跳量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical rate jump at a switch |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 两侧均按式 (7.33) 计算，前车与自车的速度各自不跳变。 |
| 数学结论 | $q^+=q^-+\Delta\sigma_2$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.physical_rate_jump`](../ILeanSafeAutonomyCBF/EventDriven/GapJump.lean#L25) |
| 适用限制 | 若车辆速度跳变须加入相应速度差。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-371"></a>

### EVT-371 · 存在共同端点速率的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact test for a common endpoint rate |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 两侧速率满足 $q^+=q^-+\delta$。 |
| 数学结论 | 存在代表两个端点的同一速率当且仅当 $\delta=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.shared_rate_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapJump.lean#L31) |
| 适用限制 | 仅检验速率相等，不保证整段正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-372"></a>

### EVT-372 · 第一层跳变公式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First-layer jump identity |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 切换处共用物理余量 $b$，速率增量为 $\delta$，增益为恒等映射。 |
| 数学结论 | $\psi_1^+=\psi_1^-+\delta$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.layer_jump`](../ILeanSafeAutonomyCBF/EventDriven/GapJump.lean#L40) |
| 适用限制 | 不对跳变求导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-373"></a>

### EVT-373 · 单次跳变后第一层安全的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact first-layer restart threshold |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 两侧物理余量相同，速率跳量为 $\delta$。 |
| 数学结论 | $q^++b\ge0$ 当且仅当 $\delta\ge-(q^-+b)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.layer_jump_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapJump.lean#L45) |
| 适用限制 | 允许等号。不能由第一层为负推断已碰撞。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-374"></a>

### EVT-374 · 对称跳量界下的鲁棒传递判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Worst-case first-layer transfer |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 给定切换前速率和余量，跳量半径 $R\ge0$。 |
| 数学结论 | 所有绝对值不超过 $R$ 的跳量均保住第一层当且仅当 $R\le q^-+b$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.all_jumps_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapJump.lean#L51) |
| 适用限制 | 最坏跳量为 $-R$，实际允许集更小时可能保守。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-375"></a>

### EVT-375 · 切换前第一层的指数下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Incoming layer floor over a hold |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 非反向闭段 $[a,t]$ 满足保持方程，实际整段高阶残差非负。 |
| 数学结论 | $\psi_1(t)\ge e^{-(t-a)}\psi_1(a)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Follows.layer_floor`](../ILeanSafeAutonomyCBF/EventDriven/GapJump.lean#L61) |
| 适用限制 | 这是保持段内的下界，未扣除跳变损失。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-376"></a>

### EVT-376 · 跳变后的误差导数分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Post-switch error decomposition |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 物理状态、质量和阻力规律共用，给出两侧扰动数据、校正量、更新前模型速度和新旧力。 |
| 数学结论 | 右读数等于旧读数减校正量，再加同力扰动增量与新侧同步及换力失配。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.jump_residual`](../ILeanSafeAutonomyCBF/EventDriven/GapResample.lean#L42) |
| 适用限制 | 两侧分别使用本段的扰动导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-377"></a>

### EVT-377 · 沿用旧读数的严格重启判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict restart test for a stale innovation |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 按旧侧单次创新更新，模型速度同步到物理速度。 |
| 数学结论 | 严格入盒等价于速率跳量加速度同步偏差、加速度读数增量加新侧失配分别严格小于对应半径，均取绝对值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.stale_inside_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapResample.lean#L50) |
| 适用限制 | 单次创新不等同历史累计校正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-378"></a>

### EVT-378 · 补偿扰动增量与右侧重采样等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equivalence of compensation and right-side resampling |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 固定旧力和同步速度，在同一模型偏置上计算。 |
| 数学结论 | 同步旧读数加同力跳量后校正等同使用右读数校正。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.resample_eq`](../ILeanSafeAutonomyCBF/EventDriven/GapResample.lean#L63) |
| 适用限制 | 需获得右侧信息或等价的增量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-379"></a>

### EVT-379 · 右侧重构的物理一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical consistency after resampling |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 同步状态，先用旧力重采样，再给定新力与物理余量。 |
| 数学结论 | 更新后的模型和读数还原右侧余量、速率及物理二阶项。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.resampled_physics`](../ILeanSafeAutonomyCBF/EventDriven/GapResample.lean#L84) |
| 适用限制 | 只在切换点计算，未给出整段解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-380"></a>

### EVT-380 · 重采样后全力窗的裕量判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Uniform acceleration margin after resampling |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 同步并用旧力重采样，换力半径 $R\ge0$，给定阈值 $\mu$ 和裕量 $\eta$。 |
| 数学结论 | 全窗加速度误差绝对值加裕量不超过阈值，当且仅当 $\lvert1-\sigma_3^+\rvert R\le M(\mu-\eta)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.resampled_margin_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapResample.lean#L98) |
| 适用限制 | 涉及新侧输入增益，未断言整个力窗均满足 QP。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-381"></a>

### EVT-381 · 重采样后可行力的严格重启

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict restart of a feasible resampled force |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 新决策满足非负半径的闭力窗问题，速率半径及裕量为正，满足全窗加速度预算。 |
| 数学结论 | 两项导数均严格入盒，且加速度通道保留指定裕量。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.GapReset.Data.resampled_restart`](../ILeanSafeAutonomyCBF/EventDriven/GapResample.lean#L108) |
| 适用限制 | 使用实际系统时须使决策模型与右侧数据一致。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-382"></a>

### EVT-382 · 共同速率执行的零跳量嵌入

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Embedding of a shared-rate execution |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 提供原有 `LimitedExecution` 证书。 |
| 数学结论 | 取各段同一速率与零跳量得到 `JumpExecution`。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.LimitedExecution.no_jump`](../ILeanSafeAutonomyCBF/EventDriven/GapSwitch.lean#L45) |
| 适用限制 | 保留原力窗、轨迹和优化器。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-383"></a>

### EVT-383 · 含跳变的有限段联合验收判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-horizon certification with rate jumps |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 给定 `JumpExecution`，初始两层非负，所有 $i\le N$ 的决策点按右侧速率满足闭窗口制动预算。对每个 $i<N$，若闭窗口 QP 可行，则指定返回值 $z_i$ 是最优对。若 $z_i$ 最优，则同一力在该闭段满足 `Follows` 且有 `HoldBudget` 证书。各段读数还原共同物理余量和本段速率，下一窗口以本段实际力为中心，切换时右侧速率等于左侧速率加 $\delta_i$。 |
| 数学结论 | 全套 `Certified` 结论成立当且仅当每次切换均有 $\delta_i\ge -\psi_1^-$，含末点右迹。结论包括 $N+1$ 点可行且最优对唯一、前 $N$ 段最优执行与严格重启、段内和切换两侧的两层安全。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.JumpExecution.recursive_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapSwitch.lean#L82) |
| 适用限制 | 终点无需再执行一段。跳量条件的必要性针对包含右侧第一层非负的联合结论，仅就 QP 可行性或物理余量而言没有此必要性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-384"></a>

### EVT-384 · 由段首预算保证含跳变的递归可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recursive feasibility from a pre-switch loss bound |
| 来源 | [第 7.3 节 · 扰动路径与切换层传递（项目补充定理）](Chapter7Coverage.md#gap-jump) |
| 数学假设 | 同一执行契约和初值。各段跳量至少为 $-L_i$，且 $L_i$ 不超过按段长折减的段首第一层。 |
| 数学结论 | 所有决策点可行且最优对唯一，各段执行最优力，两项误差导数在重启时严格入盒。段内两层安全，整个有限时域余量非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.JumpExecution.of_jump_bound`](../ILeanSafeAutonomyCBF/EventDriven/GapSwitch.lean#L128) |
| 适用限制 | 有限时域充分条件，仍需新段预算和保持证书。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="speed-floor"></a>

## 第 7.3 节 · 低速阻力与鲁棒力界

<a id="evt-385"></a>

### EVT-385 · 速度盒全正的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive speed box criterion |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 闭速度盒 $I=[v_c-s_v,v_c+s_v]$，半径非负。 |
| 数学结论 | 盒内每个速度严格正当且仅当 $v_c-s_v>0$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Box.positive_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapPositive.lean#L27) |
| 适用限制 | 只判断给定盒，不控制真车速度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-386"></a>

### EVT-386 · 带符号阻力与正速多项式的一致域

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Agreement with the positive speed polynomial |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 静摩擦系数 $c_0\ne0$，两式的一次和二次项相同。 |
| 数学结论 | 盒上两式处处相等当且仅当左端严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.signed_quadratic_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapPositive.lean#L34) |
| 适用限制 | 零点采用 $\operatorname{sgn}(0)=0$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-387"></a>

### EVT-387 · 正速盒上的带符号阻力最小点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Signed drag minimum on a positive box |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 盒左端为正，盒上阻力为带符号二次式，二次系数 $c_2>0$，质量 $M>0$。 |
| 数学结论 | 将 $(2M-c_1)/(2c_2)$ 截至速度盒，得到归一化速度项的最小点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.signed_quadratic_minimum`](../ILeanSafeAutonomyCBF/EventDriven/GapPositive.lean#L52) |
| 适用限制 | 最小化的是阻力除以质量再减两倍速度。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-388"></a>

### EVT-388 · 监测证书给出的模型速度范围

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Model speed from a guard |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 监测覆盖集合 $T$，$t\in T$。 |
| 数学结论 | 该时刻的模型速度属于监测盒。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Guard.model_speed_mem`](../ILeanSafeAutonomyCBF/EventDriven/GapPositive.lean#L58) |
| 适用限制 | 真实速度另需误差或动力学证据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-389"></a>

### EVT-389 · 沿监测轨迹替换阻力

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Replacing drag on a monitored trace |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 给定保持解、监测证书和速度盒上逐点相等的两种阻力。 |
| 数学结论 | 原读数在同一保持力下仍满足替换阻力后的保持方程。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Follows.replace_drag`](../ILeanSafeAutonomyCBF/EventDriven/GapPositive.lean#L64) |
| 适用限制 | 不推断盒外相等或新解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-390"></a>

### EVT-390 · 模型与真车的正速误差裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive speeds from a tracking margin |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 监测覆盖，速度绝对误差由非负 $\varepsilon$ 控制，且 $\varepsilon<v_c-s_v$。 |
| 数学结论 | 覆盖时刻模型与真实速度都严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Guard.positive_speeds`](../ILeanSafeAutonomyCBF/EventDriven/GapPositive.lean#L71) |
| 适用限制 | 车距误差不能单独提供所需的速度界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-391"></a>

### EVT-391 · 按减速度界估计速度下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Speed floor from a derivative bound |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 闭段上给定速度导数，处处不小于 $-D$。 |
| 数学结论 | 段内 $v(t)\ge v(a)-D(t-a)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.speed_floor`](../ILeanSafeAutonomyCBF/EventDriven/GapPositive.lean#L79) |
| 适用限制 | 按段应用，无跨切换可微假设。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-392"></a>

### EVT-392 · 按段首裕量保证真实正速

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive speed from a braking budget |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 闭段速度导数不小于 $-D$，$D\ge0$，且 $D(b-a)<v(a)$。 |
| 数学结论 | 保持段内速度严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.speed_pos_of_deceleration`](../ILeanSafeAutonomyCBF/EventDriven/GapPositive.lean#L94) |
| 适用限制 | 等号最多提供非负下界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-393"></a>

### EVT-393 · 跨零速度项的精确下确界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Infimum of a signed crossing profile |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 盒左端负、右端非负。速度项为 $c\operatorname{sgn}v-dv+kv^2$，$c,k>0$、$d\ge0$。 |
| 数学结论 | 令 $r=\min(v_c+s_v,d/(2k))$、$R=c-dr+kr^2$，下确界为 $\min(-c,R)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.CrossingDrag.isGLB`](../ILeanSafeAutonomyCBF/EventDriven/GapInfimum.lean#L103) |
| 适用限制 | $R$ 来自正支的连续延拓。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-394"></a>

### EVT-394 · 跨零速度盒上的最小点见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attaining speed on the positive branch |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 满足跨零速度项条件且 $R\le-c$。 |
| 数学结论 | 截断顶点 $r$ 取得全盒最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.CrossingDrag.minimum_at`](../ILeanSafeAutonomyCBF/EventDriven/GapInfimum.lean#L116) |
| 适用限制 | 包含正支最低值等于负侧极限的情形。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-395"></a>

### EVT-395 · 跨零盒最小点存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment criterion on a crossing box |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 速度盒与系数满足 `CrossingDrag`。 |
| 数学结论 | 存在满足 `Minimum` 的速度当且仅当 $R\le-c$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.CrossingDrag.minimum_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapInfimum.lean#L123) |
| 适用限制 | 不能从闭盒紧性直接断言取到下确界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-396"></a>

### EVT-396 · 单位系数跨零速度项不取下确界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unattained infimum for unit signed drag |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 左端负、右端非负，速度项为 $\operatorname{sgn}v-v+v^2$。 |
| 数学结论 | 下确界为 $-1$，且不存在最小点。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.unit_signed_infimum`](../ILeanSafeAutonomyCBF/EventDriven/GapInfimum.lean#L135) |
| 适用限制 | 左端恰为零时不适用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-397"></a>

### EVT-397 · 最小点提供精确下确界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Infimum from a minimum witness |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 有速度项的盒内最小点见证。 |
| 数学结论 | 该点函数值是速度项像集的下确界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Minimum.isGLB`](../ILeanSafeAutonomyCBF/EventDriven/GapFloor.lean#L33) |
| 适用限制 | 反向需要下确界可达。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-398"></a>

### EVT-398 · 固定速度下的最坏角点属于盒

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Membership of the worst corner |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 速度属于闭速度盒，其他半径非负。 |
| 数学结论 | 其余四项取下端时的读数属于独立盒。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Box.contains_corner`](../ILeanSafeAutonomyCBF/EventDriven/GapFloor.lean#L40) |
| 适用限制 | 不推断物理轨迹能经过该角点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-399"></a>

### EVT-399 · 鲁棒行任意下界的等价判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Characterization of robust row bounds |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 质量 $M>0$，读数取独立盒，记四项偏置为 $C$。 |
| 数学结论 | 整行处处至少为 $c$ 当且仅当 $c+u/M-C$ 是速度项下界。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.row_bound_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapFloor.lean#L49) |
| 适用限制 | 依赖四个下端可同时取到。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-400"></a>

### EVT-400 · 速度项下界向整行传递

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lifting a lower bound on the speed term |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | $L$ 是速度项下界。 |
| 数学结论 | 每个盒内读数的鲁棒行至少为 $L+C-u/M$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.row_of_lower`](../ILeanSafeAutonomyCBF/EventDriven/GapFloor.lean#L69) |
| 适用限制 | 一般下界可能保守。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-401"></a>

### EVT-401 · 鲁棒行的精确下确界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact infimum of the robust row |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | $L$ 是速度项下确界，读数取独立盒。 |
| 数学结论 | 整行下确界为 $L+C-u/M$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.row_isGLB`](../ILeanSafeAutonomyCBF/EventDriven/GapFloor.lean#L77) |
| 适用限制 | 不要求取到下确界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-402"></a>

### EVT-402 · 鲁棒行非负与力上界等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust force limit via an infimum |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 质量为正且已知速度项的精确下确界 $L$。 |
| 数学结论 | 全盒鲁棒行非负当且仅当 $u\le M(L+C)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.robust_iff_glb`](../ILeanSafeAutonomyCBF/EventDriven/GapFloor.lean#L87) |
| 适用限制 | 约束为非严格不等式。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-403"></a>

### EVT-403 · 力上限对速度项下界的灵敏度

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Change in force cap |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 固定模型与盒，令 $K,L$ 为速度项 $F_n(v)/M-2v$ 的两个下界参数，代数恒等式允许任意实数取值。 |
| 数学结论 | 截入物理力区间前，$\operatorname{cap}(K)-\operatorname{cap}(L)=(K-L)M$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.FloorDecision.cap_sub`](../ILeanSafeAutonomyCBF/EventDriven/GapFloorProgram.lean#L50) |
| 适用限制 | 公式本身不证明参数是速度项在整个速度盒上的有效下界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-404"></a>

### EVT-404 · 硬约束集对速度项下界的单调性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Monotonicity of the hard force set |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 同一决策数据，速度项 $F_n(v)/M-2v$ 的下界参数满足 $L\le K$。 |
| 数学结论 | 使用 $L$ 的硬可行集包含于使用 $K$ 的集合。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.FloorDecision.hard_mono`](../ILeanSafeAutonomyCBF/EventDriven/GapFloorProgram.lean#L54) |
| 适用限制 | 不保证严格包含。将较大的参数用于安全保证时，仍须验证它在整个速度盒上都是有效下界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-405"></a>

### EVT-405 · 下界型力约束的可靠性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Soundness of a lower bound force constraint |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 对速度盒内每个 $v$ 都有 $L\le F_n(v)/M-2v$，力满足相应 QP 硬约束。 |
| 数学结论 | 全盒鲁棒行非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.FloorDecision.robust`](../ILeanSafeAutonomyCBF/EventDriven/GapFloorProgram.lean#L59) |
| 适用限制 | 单向保证，尚需执行条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-406"></a>

### EVT-406 · 精确下确界型硬约束的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact hard constraint via the infimum |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 给定独立盒，记其速度区间为 $I$，$L=\inf_{v\in I}(F_n(v)/M-2v)$。 |
| 数学结论 | 硬约束等价于物理力区间与全盒鲁棒行非负同时成立。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.FloorDecision.hard_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapFloorProgram.lean#L65) |
| 适用限制 | 无需速度项在 $I$ 上取得最小值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-407"></a>

### EVT-407 · 下界型松弛 QP 可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of the lower bound QP |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 物理力界有序，CLF 松弛无上界。 |
| 数学结论 | 给定参数的 QP 可行当且仅当物理力下限不超过相应力上限。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.FloorDecision.feasible_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapFloorProgram.lean#L73) |
| 适用限制 | 参数可靠性另查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-408"></a>

### EVT-408 · 下界型问题的二次规划表示

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Quadratic form of the lower bound program |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 冻结模型和决策数据，给定数值参数。 |
| 数学结论 | 目标与三条仿射约束构成二次规划。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.FloorDecision.quadratic`](../ILeanSafeAutonomyCBF/EventDriven/GapFloorProgram.lean#L83) |
| 适用限制 | 不涉及求解算法。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-409"></a>

### EVT-409 · 下界型 QP 的唯一最优性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique optimum for the lower bound program |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 正质量、正松弛罚权、闭力区间截断。 |
| 数学结论 | 力和松弛量组成的唯一最优对存在当且仅当问题可行。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.FloorDecision.unique_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapFloorProgram.lean#L89) |
| 适用限制 | 点态最优性不蕴含经典保持解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-410"></a>

### EVT-410 · 下界型力的单段安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety on a hold with a lower bound |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 对速度盒内每个 $v$ 都有 $L\le F_n(v)/M-2v$。力满足对应 QP 硬约束，闭段有同一力的保持解 `Follows` 和监测证书 `Guard`，两层初值非负。 |
| 数学结论 | 闭保持段上车距余量及第一层均非负。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.FloorDecision.safe_hold`](../ILeanSafeAutonomyCBF/EventDriven/GapFloorProgram.lean#L98) |
| 适用限制 | 不从可行性推出解存在或无限次重启。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-411"></a>

### EVT-411 · 最小点接口与下界接口的兼容性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Compatibility with the minimum based program |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 原决策给出速度盒内使速度项 $F_n(v)/M-2v$ 取得最小值的点。 |
| 数学结论 | 以该点的速度项值构造新 QP，得到与原问题相等的 `PointProblem`。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.Decision.asFloor_qp`](../ILeanSafeAutonomyCBF/EventDriven/GapFloorProgram.lean#L111) |
| 适用限制 | 包括残差、代价与硬约束，未改动力学。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-412"></a>

### EVT-412 · 零速起步的平衡必要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Necessary balance at rest |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | $a<b$，$c>0$，$g$ 在零点连续，$\dot v=g(v)-c\operatorname{sgn}v$ 在含左端的半开段上有零速初解。 |
| 数学结论 | 必有 $g(0)=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.signed_rest_balance`](../ILeanSafeAutonomyCBF/EventDriven/GapRest.lean#L33) |
| 适用限制 | 需方程在初始右导数处也成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-413"></a>

### EVT-413 · 零初速标量经典解存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Classical scalar existence from rest |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | 正长闭段，$c>0$，冻结场中 $g$ 在零点连续。 |
| 数学结论 | 带符号阻力的标量方程存在零初速经典解当且仅当 $g(0)=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.signed_rest_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapRest.lean#L77) |
| 适用限制 | 充分性取静止解，不主张唯一性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="evt-414"></a>

### EVT-414 · 零初速速度与车距联立解存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Classical speed and gap existence from rest |
| 来源 | [第 7.3 节 · 低速阻力与鲁棒力界（项目补充定理）](Chapter7Coverage.md#speed-floor) |
| 数学假设 | $a<b$，$c>0$，$g$ 在零点连续。闭段 $[a,b]$ 上的冻结方程为 $\dot v=g(v)-c\operatorname{sgn}(v)$、$\dot z=q-v$，常量 $q$ 与初距 $z(a)$ 给定，$v(a)=0$。 |
| 数学结论 | 存在满足上述初值的二维经典解当且仅当 $g(0)=0$。充分性可取 $v(t)=0$、$z(t)=z(a)+q(t-a)$。 |
| Lean 声明 | [`SafeAutonomyCBF.EventDriven.Gap.signed_gap_rest_iff`](../ILeanSafeAutonomyCBF/EventDriven/GapRest.lean#L91) |
| 适用限制 | 不涵盖微分包含或仅几乎处处满足方程的解。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.1 节 · 自由终止时间与参考规划

<a id="foc-001"></a>

### FOC-001 · 分离时间代价的积分恒等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Free-time integral cost decomposition |
| 来源 | [第 8.1 节 · 自由终止时间与参考规划（项目补充定理）](Chapter8Coverage.md#planning) |
| 数学假设 | 候选过程的运行代价在自身时域上可积，时间权重为常数。 |
| 数学结论 | $J_\beta(p)=\beta(T_p-t_0)+I_p$ 等于式 (8.1) 的积分，其中 $I_p=\int_{t_0}^{T_p}C(x_p(t),u_p(t),t)\,dt$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.cost_eq_integral`](../ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean#L21) |
| 适用限制 | 等式本身对实权重成立，原书模型另取 $\beta\ge0$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-002"></a>

### FOC-002 · 运行代价给出的时间项下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Time charge as a lower bound |
| 来源 | [第 8.1 节 · 自由终止时间与参考规划（项目补充定理）](Chapter8Coverage.md#planning) |
| 数学假设 | 过程满足共同沿程约束，时长正，运行代价非负。 |
| 数学结论 | $\beta(T_p-t_0)\le J_\beta(p)$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Admissible.time_cost_le`](../ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean#L28) |
| 适用限制 | 数值下界不能代替优化时的可积性检查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-003"></a>

### FOC-003 · 达到硬目标时终端罚项消失

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vanishing terminal penalty at the target |
| 来源 | [第 8.1 节 · 自由终止时间与参考规划（项目补充定理）](Chapter8Coverage.md#planning) |
| 数学假设 | 候选过程满足全部硬约束，包括 $x(T_p)=\bar X$。 |
| 数学结论 | 任意终端罚权下，软代价都等于原始代价。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Feasible.softCost_eq`](../ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean#L34) |
| 适用限制 | 只比较同一过程的两个值，未改变两类问题的可行域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-004"></a>

### FOC-004 · 软终端最优解迁移到硬目标的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hard optimality of a soft terminal optimum |
| 来源 | [第 8.1 节 · 自由终止时间与参考规划（项目补充定理）](Chapter8Coverage.md#planning) |
| 数学假设 | 已在保留沿程约束及可积性的软终端域上取得全局最优。 |
| 数学结论 | 该过程在硬终端问题中最优，当且仅当它精确到达目标。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.SoftOptimal.hard_iff`](../ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean#L39) |
| 适用限制 | 不保证有限罚权能使目标等式成立。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-005"></a>

### FOC-005 · 自由终时最优性的同域与跨域判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Same-horizon and cross-horizon optimality |
| 来源 | [第 8.1 节 · 自由终止时间与参考规划（项目补充定理）](Chapter8Coverage.md#planning) |
| 数学假设 | 时间权重固定。所有比较对象都满足硬约束和运行代价可积性。 |
| 数学结论 | 全局最优等价于自身有效、在相同终时最小化运行代价积分、且原总代价不高于任一不同终时的有效过程。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.optimal_iff_same_and_other_times`](../ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean#L49) |
| 适用限制 | 仅在单一时域求优不够。无需假设每个时域都取到最小值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-006"></a>

### FOC-006 · 可达代价集紧致时全局最优解存在

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment on a compact set of realized costs |
| 来源 | [第 8.1 节 · 自由终止时间与参考规划（项目补充定理）](Chapter8Coverage.md#planning) |
| 数学假设 | 有效过程非空，且这些过程实际取到的总代价值构成紧集。 |
| 数学结论 | 存在达到全局最小值的有效过程。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hasOptimum_of_compact_costs`](../ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean#L66) |
| 适用限制 | 输入盒有界或者代价下有界都不能直接提供所需紧致性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-007"></a>

### FOC-007 · 给定必要条件的候选筛选判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restricting a search to necessary candidates |
| 来源 | [第 8.1 节 · 自由终止时间与参考规划（项目补充定理）](Chapter8Coverage.md#planning) |
| 数学假设 | 每个最优过程都通过指定测试，且原问题至少有一个最优解。 |
| 数学结论 | 过程最优当且仅当自身有效、通过测试，并在所有通过测试的有效过程中取得最小代价。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Necessary.optimal_iff`](../ILeanSafeAutonomyCBF/OptimalControl/FreePlanning.lean#L74) |
| 适用限制 | 不推导具体必要条件，不能把通过测试单独用作充分条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.1 节 · 可变尺度与归一化

<a id="foc-008"></a>

### FOC-008 · 正有限归一化尺度存在的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Existence of positive finite normalizers |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | 对每个有效终时，在整个状态域、允许输入集和相应闭时域上形成运行代价值集。 |
| 数学结论 | 每个有效终时都可选出正实数上确界，当且仅当各值集均有上界且包含正值。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.exists_scale_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L26) |
| 适用限制 | 不要求上确界取到。若没有有效过程，两边均真且不能说明可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-009"></a>

### FOC-009 · 精确归一化尺度随终时单调

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Monotonicity of the exact scale |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | 同一规划问题，尺度满足正有限上确界条件，两个过程有效且 $T_p\le T_q$。 |
| 数学结论 | 时间域嵌套推出 $M(T_p)\le M(T_q)$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.IsScale.mono`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L41) |
| 适用限制 | 单调性不保证排序不变。不能改用两条轨迹各自沿程的最大值来推理。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-010"></a>

### FOC-010 · 全域尺度控制沿程运行代价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Bounding running costs along a valid plan |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | 尺度为式 (8.5) 的正有限上确界，过程有效，时刻在闭时域内。 |
| 数学结论 | 该点的实际运行代价不超过对应的 $M(T_p)$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.IsScale.along`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L48) |
| 适用限制 | 需要状态属于取上确界的域且输入允许。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-011"></a>

### FOC-011 · 归一化代价的积分恒等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Normalized integral cost decomposition |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | 运行代价在该候选自身时域上可积，分母只依赖终时。 |
| 数学结论 | 式 (8.6) 等于 $N(p)=\alpha(T_p-t_0)+(1-\alpha)I_p/M(T_p)$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.normalized_eq_integral`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L54) |
| 适用限制 | Lean 的除法是全函数，使用为归一化模型时仍须证明分母严格为正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-012"></a>

### FOC-012 · 时间权重换算的非负性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative converted time price |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | $0\le\alpha<1$，$m>0$。 |
| 数学结论 | 式 (8.5) 给出的 $\alpha m/(1-\alpha)$ 非负。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.timeWeight_nonneg`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L64) |
| 适用限制 | 不适用 $\alpha=1$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-013"></a>

### FOC-013 · 两个时域共用时间权重的精确条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Equality of converted weights across horizons |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | $0<\alpha<1$，按式 (8.5) 换算两项尺度。 |
| 数学结论 | 换算所得时间权重相同当且仅当两个尺度相等。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.timeWeight_eq_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L70) |
| 适用限制 | $\alpha=0$ 时所有换算权重都为零，不能反推尺度相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-014"></a>

### FOC-014 · 逐终时换权与归一化的比例关系

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Planwise relation to the recomputed objective |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | $\alpha<1$，当前尺度 $M_p=M(T_p)>0$，记 $R_p=J_{\alpha M_p/(1-\alpha)}(p)$。 |
| 数学结论 | $N(p)=(1-\alpha)R_p/M_p$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.normalized_eq_scaled`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L76) |
| 适用限制 | 该恒等式逐过程成立。比例因子依赖候选，不能直接在全域消去。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-015"></a>

### FOC-015 · 相同正尺度下的目标比较等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Comparison with a common positive scale |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | $\alpha<1$，两个候选的归一化尺度都等于 $m>0$。 |
| 数学结论 | 归一化代价的弱序等价于按同一 $\beta=\alpha m/(1-\alpha)$ 计算的原代价弱序。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.normalized_le_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L85) |
| 适用限制 | 比较可跨终时。共同尺度可取外部统一界，此时应说明是否仍是式 (8.5) 的精确上确界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-016"></a>

### FOC-016 · 共同正尺度下的最优解集等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Coincidence of argmin sets under a common scale |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | $0\le\alpha<1$，每个有效候选的尺度均为同一 $m>0$。 |
| 数学结论 | 归一化问题和按式 (8.5) 统一换权的原问题具有相同的全部最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.normalized_optimal_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L95) |
| 适用限制 | 结论允许两边均不取到最小值，不由此断言存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-017"></a>

### FOC-017 · 零时间偏好端点的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero time fraction with fixed normalization |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | $\alpha=0$，使用统一正常数 $m$。 |
| 数学结论 | 归一化最优与 $\beta=0$ 时原问题最优等价。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.zero_optimal_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L105) |
| 适用限制 | 无需计算 $0/0$。变化的尺度可能改变纯运行代价排序。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-018"></a>

### FOC-018 · 纯时间端点的最优性判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Minimum time at the unit endpoint |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | $\alpha=1$，直接按式 (8.6) 在同一有效域上比较。 |
| 数学结论 | 候选最优当且仅当有效且终时不晚于任何有效竞争者。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.one_optimal_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L112) |
| 适用限制 | 不代入式 (8.5)。若最短时间问题放宽可积性，比较域需另核对。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-019"></a>

### FOC-019 · 变化尺度的两两交叉比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Cross comparison at distinct scales |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | $\alpha<1$，两个候选的尺度都严格为正，$R$ 是逐时域换权的总代价。 |
| 数学结论 | $N(p)\le N(q)$ 当且仅当 $R_p M_q\le R_q M_p$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.normalized_le_iff_cross`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L118) |
| 适用限制 | 分母随候选变化时不能只比较 $R_p,R_q$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-020"></a>

### FOC-020 · 由固定时间罚权反求偏好参数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recovering the trade-off from a given weight |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | $\beta\ge0$，$m>0$。 |
| 数学结论 | $\alpha=\beta/(\beta+m)\in[0,1)$ 且按式 (8.5) 换回后恰得原权重。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.tradeoff_of_weight`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L126) |
| 适用限制 | 尺度改变时同一原始权重可能对应不同偏好。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-021"></a>

### FOC-021 · 变化尺度下单个候选最优的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Single-plan optimality at variable scales |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | $p$ 有效，$\alpha<1$，所有有效过程的尺度严格为正。 |
| 数学结论 | $p$ 归一化最优当且仅当对每个有效 $q$ 均有 $R_p M_q\le R_q M_p$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.normalized_min_iff_cross`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L138) |
| 适用限制 | 只判定给定候选，不预设每个时域有最优解。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-022"></a>

### FOC-022 · 变化尺度下最优解集合相同的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact preservation of all minimizers at variable scales |
| 来源 | [第 8.1 节 · 可变尺度与归一化（项目补充定理）](Chapter8Coverage.md#normalization) |
| 数学假设 | 在同一有效域上，原目标 $J$ 有最优解 $p$，$\alpha<1$ 且各尺度严格为正。 |
| 数学结论 | 最优集完全相同当且仅当每个与 $p$ 同价的有效 $q$ 满足 $R_p M_q=R_q M_p$，每个原价更高者满足 $R_p M_q<R_q M_p$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.normalized_argmin_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Normalization.lean#L149) |
| 适用限制 | 原目标可为固定权重或逐时域换权目标。只需相对最优基准的比较，不要求保留全部非最优过程间的排序。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.1 节 · 受扰执行与参考跟踪

<a id="foc-023"></a>

### FOC-023 · 同一执行满足标称动力学的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nominal dynamics for the same execution |
| 来源 | [第 8.1 节 · 受扰执行与参考跟踪（项目补充定理）](Chapter8Coverage.md#execution) |
| 数学假设 | $p$ 在正时长闭区间 $I=[t_0,t_f]$ 上满足式 (8.7) 及跟踪问题的执行约束。 |
| 数学结论 | 同一状态与输入也满足标称方程 (2.11)，当且仅当每个 $t\in I$ 均有 $w(t)=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Feasible.nominal_iff`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L75) |
| 适用限制 | 采用经典区间解，端点取单侧导数。改变输入以抵消扰动会改变所比较的过程。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-024"></a>

### FOC-024 · 执行过程进入原规划比较域的条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Eligibility of an execution for the original planning problem |
| 来源 | [第 8.1 节 · 受扰执行与参考跟踪（项目补充定理）](Chapter8Coverage.md#execution) |
| 数学假设 | $p$ 满足跟踪问题的执行约束，规划与执行共用初值、状态域、状态盒及输入盒。 |
| 数学结论 | $p$ 属于原规划的有效比较域，当且仅当扰动在整段为零、各物理安全约束全程成立、终端达到目标且原运行代价可积。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Feasible.valid_iff`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L87) |
| 适用限制 | 跟踪代价可积不能替代原运行代价可积。结论只判定比较资格。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-025"></a>

### FOC-025 · 匹配扰动下的高阶安全证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | High-order safety certificate for a matched disturbance |
| 来源 | [第 8.1 节 · 受扰执行与参考跟踪（项目补充定理）](Chapter8Coverage.md#execution) |
| 数学假设 | 给定可行执行及第 $j$ 个安全输出，阶数 $m>0$。沿解有 $g(x)v_t(u)=g(x)u+w(t)$，且 $v_t$ 将所给行的允许集映入对应 HOCBF 输入集。初值在高阶交集中，沿解各受约束层可微，低层输入系数为零，增益在负半轴非正。 |
| 数学结论 | 整个执行闭区间上 $b_j(x(t))\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Feasible.safe_of_hocbf`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L102) |
| 适用限制 | 要逐个输出核查。等效输入也须满足输入界。一般加性扰动未必可通过输入通道表示。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-026"></a>

### FOC-026 · 已知最优参考时的规划最优性判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Planning optimality relative to a certified optimal reference |
| 来源 | [第 8.1 节 · 受扰执行与参考跟踪（项目补充定理）](Chapter8Coverage.md#execution) |
| 数学假设 | 参考过程 $p^\ast$ 已在原自由终时问题中对权重 $\beta$ 达到全局最优，$p$ 为相同时域上的可行执行。 |
| 数学结论 | $p$ 对同一权重也达到原规划全局最优，当且仅当它属于原规划的有效比较域且两条过程的运行代价积分相等。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Feasible.planning_optimal_iff`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L125) |
| 适用限制 | 参考最优性必须相对于原模型和全部终时成立。简化模型上的最优性不能代替这一前提。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-027"></a>

### FOC-027 · 固定参考时域上的跟踪代价非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative tracking cost on the reference horizon |
| 来源 | [第 8.1 节 · 受扰执行与参考跟踪（项目补充定理）](Chapter8Coverage.md#execution) |
| 数学假设 | 参考终时 $t_f>t_0$，给定任一候选过程，并在它的实际状态处计算参考输入。 |
| 数学结论 | 式 (8.8) 的输入误差平方积分非负。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.cost_nonneg`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L139) |
| 适用限制 | 不要求候选可行。Lean 的积分为全函数，代价比较仍须核查可积性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-028"></a>

### FOC-028 · 连续输入误差下的零代价判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero cost for continuous input error |
| 来源 | [第 8.1 节 · 受扰执行与参考跟踪（项目补充定理）](Chapter8Coverage.md#execution) |
| 数学假设 | 误差 $e(t)=u(t)-h(u^\ast(t),x^\ast(t),x(t))$ 在正时长参考闭区间上连续。 |
| 数学结论 | 式 (8.8) 的积分为零当且仅当整段逐点满足 $u(t)=u_{\rm ref}(t)$，含两端点。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.cost_eq_zero_iff`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L143) |
| 适用限制 | 缺少连续性时，单点误差可不影响积分。输入跟踪本身不保证状态相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-029"></a>

### FOC-029 · 精确跟踪达到执行全局最优

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global execution optimality by exact tracking |
| 来源 | [第 8.1 节 · 受扰执行与参考跟踪（项目补充定理）](Chapter8Coverage.md#execution) |
| 数学假设 | 候选过程满足执行约束，且在参考闭区间上逐点跟踪按自身状态计算的参考输入。 |
| 数学结论 | 输入误差平方可积，跟踪代价为零，并在所有可积可行执行中达到全局最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Feasible.optimal_of_exact`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L149) |
| 适用限制 | 仅比较式 (8.8) 的代价。结论不含最优解唯一性或原规划最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-030"></a>

### FOC-030 · 存在精确可行执行时最优输入的必要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact tracking by optimizers with continuous error |
| 来源 | [第 8.1 节 · 受扰执行与参考跟踪（项目补充定理）](Chapter8Coverage.md#execution) |
| 数学假设 | 存在一条逐点精确跟踪的可行执行。另给一条式 (8.8) 的全局最优执行，其输入误差在闭区间上连续。 |
| 数学结论 | 该最优执行在每个时刻均精确跟踪由自身状态确定的参考输入。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.IsOptimal.exact_of_continuous`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L159) |
| 适用限制 | 需要精确可行的比较过程。反馈参考依赖实际状态，两条执行的参考输入可不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-031"></a>

### FOC-031 · 标称过程直接回放的最优性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Optimal replay of a nominal plan |
| 来源 | [第 8.1 节 · 受扰执行与参考跟踪（项目补充定理）](Chapter8Coverage.md#execution) |
| 数学假设 | 参考过程满足原标称动力学及沿程约束。扰动在参考时域为零，参考映射沿计划返回原输入，全部执行 HOCBF 行与启用的 CLF 行均接受该输入。 |
| 数学结论 | 直接回放参考过程满足执行约束，跟踪代价为零，且达到式 (8.8) 的全局最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.optimal_replay`](../ILeanSafeAutonomyCBF/OptimalControl/ReferenceTracking.lean#L169) |
| 适用限制 | 无需假设参考过程在原问题中达到最优。简化模型所得计划仍须单独核对标称动力学和各执行行。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子

<a id="foc-032"></a>

### FOC-032 · 线性动力学下的规划轨迹判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Trajectory criterion for linear planning dynamics |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 规划模型的漂移等于连续线性映射 $A$，输入映射恒为 $B$。 |
| 数学结论 | 闭区间上的标称解条件等价于逐时满足 $\dot x=Ax+Bu$，端点按区间导数解释。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.LinearModel.solution_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Hamiltonian.lean#L62) |
| 适用限制 | 只判定给定轨迹的动力学，未证明线性化误差可忽略。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-033"></a>

### FOC-033 · 简化哈密顿函数的状态偏导

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State derivative of the reduced Hamiltonian |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 固定 $t,u,\lambda$，运行代价关于状态有 Fréchet 导数 $q$。 |
| 数学结论 | 式 (8.11) 对状态的偏导为 $q+\lambda\circ A$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hamiltonian_state`](../ILeanSafeAutonomyCBF/OptimalControl/Hamiltonian.lean#L69) |
| 适用限制 | 协态是连续线性泛函，用复合表示矩阵转置作用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-034"></a>

### FOC-034 · 简化哈密顿函数的输入偏导

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Input derivative of the reduced Hamiltonian |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 固定 $t,x,\lambda$，运行代价关于输入有 Fréchet 导数 $r$。 |
| 数学结论 | 式 (8.11) 对输入的偏导为 $r+\lambda\circ B$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hamiltonian_input`](../ILeanSafeAutonomyCBF/OptimalControl/Hamiltonian.lean#L76) |
| 适用限制 | 导数存在未必为零，活跃边界要另查受限变分。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-035"></a>

### FOC-035 · 经典极值方程的展开等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Expansion of the classical extremal equations |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 已给出运行代价沿过程的状态偏导 $C_x$、输入偏导 $C_u$ 及其真实导数证明。 |
| 数学结论 | 简化哈密顿函数的四项极值条件等价于 $\dot\lambda=-(C_x+\lambda\circ A)$、$C_u+\lambda\circ B=0$、$H(T)=0$ 及 $\lambda(T)=\nu$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.extremal_iff`](../ILeanSafeAutonomyCBF/OptimalControl/Hamiltonian.lean#L84) |
| 适用限制 | 固定硬目标，无终端代价。该等价仅展开方程，不保证轨迹可行或最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-036"></a>

### FOC-036 · 标量积分器的常协态证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Constant costate certificate for the scalar integrator |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 采用 $A=0,B=1$。沿程 $C_x=0$、$C_u=-c$ 且终点满足 $C(T)+c u(T)+\beta=0$。 |
| 数学结论 | 取协态和终端乘子均为常数 $c$ 所表示的线性泛函，满足式 (8.12)–(8.14) 及协态终端条件。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.integrator_extremal`](../ILeanSafeAutonomyCBF/OptimalControl/Hamiltonian.lean#L104) |
| 适用限制 | 核验简化方程，仍要单独验证动力学、边界和路径约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-037"></a>

### FOC-037 · 严格不等式对应零乘子

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero multiplier for a strict inequality |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 一行满足 $g\le0$、$\mu\ge0$、$\mu g=0$ 且 $g<0$。 |
| 数学结论 | 该行的乘子为零。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.SlackPair.zero_of_strict`](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean#L23) |
| 适用限制 | 反向推论不成立，活跃行也允许零乘子。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-038"></a>

### FOC-038 · 零乘子与路径约束的等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero multipliers and pointwise path feasibility |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 给定任一状态和控制，五组路径乘子全部取零。 |
| 数学结论 | 逐行满足原始不等式、对偶非负及互补，当且仅当输入盒、状态盒和所有安全行同时满足。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.zero_complementary_iff`](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean#L51) |
| 适用限制 | 只检查当前点。未检查独立域 $X$、轨迹、驻值或端点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-039"></a>

### FOC-039 · 全部路径约束不活跃时乘子消失

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vanishing multipliers for inactive rows |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 五组乘子均满足互补，输入上下界、状态上下界及所有安全行都严格。 |
| 数学结论 | 所有路径乘子构成的向量等于零向量。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Complementary.zero_of_inactive`](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean#L68) |
| 适用限制 | 不限制协态和硬目标等式乘子。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-040"></a>

### FOC-040 · 互补点上两种哈密顿函数取值相同

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hamiltonian values at a complementary point |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 五组不等式均为有限族，给定状态和输入处满足逐行互补。 |
| 数学结论 | 式 (8.10) 和式 (8.11) 在该点的函数值相等。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Complementary.value`](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean#L98) |
| 适用限制 | 活跃行可保留非零导数贡献，点值相等不足以消去偏导中的乘子。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-041"></a>

### FOC-041 · 非活跃点冻结乘子后的函数恒等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hamiltonian reduction at an inactive point |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 有限组不等式在当前点均不活跃且对应乘子满足互补。 |
| 数学结论 | 冻结当前乘子后，增广和简化哈密顿函数在所有试探状态与输入上相等。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Complementary.reduction`](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean#L106) |
| 适用限制 | 仅冻结当前点的乘子，不约束其他时刻的乘子选择。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-042"></a>

### FOC-042 · 增广哈密顿函数的输入偏导

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Input derivative of the augmented Hamiltonian |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 五组不等式均为有限族，固定协态与乘子，运行代价具有输入偏导 $r$。 |
| 数学结论 | 式 (8.10) 的输入偏导为 $r+\lambda\circ B+\sum_i(\mu_{a,i}-\mu_{b,i})e_i$，其中 $e_i$ 是输入坐标泛函。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.augmented_input`](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean#L112) |
| 适用限制 | 这里只计算偏导，不预设边界点满足无约束驻值方程。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-043"></a>

### FOC-043 · 增广哈密顿函数的状态偏导

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State derivative of the augmented Hamiltonian |
| 来源 | [第 8.2.1 节 · 线性模型、哈密顿函数与路径乘子（项目补充定理）](Chapter8Coverage.md#hamiltonian) |
| 数学假设 | 五组不等式均为有限族，固定协态与乘子，运行代价具有状态偏导 $q$，各安全函数为 $C^1$。 |
| 数学结论 | 状态偏导为 $q+\lambda\circ A+\sum_i(\mu_{c,i}-\mu_{d,i})e_i-\sum_j\mu_{e,j}Db_j$，其中 $e_i$ 是状态坐标泛函。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.augmented_state`](../ILeanSafeAutonomyCBF/OptimalControl/HamiltonianRows.lean#L123) |
| 适用限制 | 对点值函数求导。未推导含状态约束的测度乘子或弧段接合条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.1 节 · 简化问题迁移与全局充分条件

<a id="foc-044"></a>

### FOC-044 · 跨模型严格保序下的全局最优性迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transferring optimality by a strictly order-preserving map |
| 来源 | [第 8.2.1 节 · 简化问题迁移与全局充分条件（项目补充定理）](Chapter8Coverage.md#transfer) |
| 数学假设 | 原问题 $P$ 中 $p$ 有效，映射 $\varphi$ 把全部有效过程送入模型 $Q$ 的有效域并保持任意两者间的严格代价次序，且 $\varphi(p)$ 在 $Q$ 中最优。 |
| 数学结论 | 过程 $p$ 在 $P$ 中全局最优。两边可采用不同动力学和不同时间权重。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.IsOptimal.transfer`](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L27) |
| 适用限制 | 要求比较所有原问题有效过程。只映射一个参考过程或只保留弱不等式，都不足以排除代价并列后丢失最优性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-045"></a>

### FOC-045 · 同动力学下放松约束的可行性方向

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preserving feasibility under constraint relaxation |
| 来源 | [第 8.2.1 节 · 简化问题迁移与全局充分条件（项目补充定理）](Chapter8Coverage.md#transfer) |
| 数学假设 | $P$ 与 $Q$ 的初时、端点、漂移、增益及运行代价相同。原输入、状态域和状态盒分别包含在放松后的集合内，原安全条件在原状态域蕴含放松后的安全条件。$p$ 在 $P$ 可行。 |
| 数学结论 | $p$ 在放松模型 $Q$ 中可行。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Relaxation.feasible`](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L50) |
| 适用限制 | 反向蕴含一般不成立。该结论采用硬终端约束，不需预设最优解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-046"></a>

### FOC-046 · 放松最优解返回原问题的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact feasibility test for a relaxed optimum |
| 来源 | [第 8.2.1 节 · 简化问题迁移与全局充分条件（项目补充定理）](Chapter8Coverage.md#transfer) |
| 数学假设 | $Q$ 只放松 $P$ 的路径约束，两模型满足 Relaxation 的全部条件并采用同一时间权重，$p$ 在 $Q$ 中全局最优。 |
| 数学结论 | $p$ 在 $P$ 中全局最优，当且仅当它在 $P$ 中满足全部硬约束。原代价可积性由同一初时及运行代价推得。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Relaxation.optimal_iff_feasible`](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L67) |
| 适用限制 | 约束放松没有改变动力学、起终点及目标。改变模型时需另证有效域和比较关系。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-047"></a>

### FOC-047 · 各固定终时取到最小值时的全局比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global comparison by attained fixed-time minima |
| 来源 | [第 8.2.1 节 · 简化问题迁移与全局充分条件（项目补充定理）](Chapter8Coverage.md#transfer) |
| 数学假设 | 有效过程的终时恰构成 $S$，对每个 $T\in S$，固定该终时的最小总代价 $F(T)$ 都可达到。候选 $p$ 有效。 |
| 数学结论 | $p$ 全局最优当且仅当 $J_\beta(p)=F(T_p)$，且 $F$ 在 $S$ 上于 $T_p$ 取到全局最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.TimeProfile.optimal_iff`](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L87) |
| 适用限制 | 只知道固定终时的下确界时不能直接提供所需的取到性证据。结论不要求 $S$ 凸。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-048"></a>

### FOC-048 · 可达终时内点的最优值导数必要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vanishing derivative at an interior optimal time |
| 来源 | [第 8.2.1 节 · 简化问题迁移与全局充分条件（项目补充定理）](Chapter8Coverage.md#transfer) |
| 数学假设 | 有精确且逐终时可达的最优值函数 $F$，原问题全局最优过程的终时 $T_p$ 属于可达终时集 $S$ 的内部，$F$ 在该点可导，导数为 $d$。 |
| 数学结论 | $d=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.TimeProfile.deriv_eq_zero`](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L101) |
| 适用限制 | 不需凸性。边界最优点可以有非零导数。将这个导数解释成终端哈密顿量还需独立的等式证明。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-049"></a>

### FOC-049 · 凸下界与方向导数符号保证自由终时最优性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Free-time optimality via a convex minorant |
| 来源 | [第 8.2.1 节 · 简化问题迁移与全局充分条件（项目补充定理）](Chapter8Coverage.md#transfer) |
| 数学假设 | 凸函数 $F$ 的定义域 $S$ 覆盖所有有效终时。每个有效 $q$ 都满足 $F(T_q)\le J_\beta(q)$，有效 $p$ 处取等号。$F$ 在 $T_p$ 可导，导数 $d$ 对每个有效 $q$ 满足 $d(T_q-T_p)\ge0$。 |
| 数学结论 | $p$ 在全部有效过程上达到全局最优。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.optimal_of_convex_minorant`](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L108) |
| 适用限制 | 允许终时在边界，其他终时无需达到此凸下界。仅运行代价关于输入凸不足以替代这个条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-050"></a>

### FOC-050 · 凸最优值函数下的内点驻值判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Stationarity criterion for a convex time profile |
| 来源 | [第 8.2.1 节 · 简化问题迁移与全局充分条件（项目补充定理）](Chapter8Coverage.md#transfer) |
| 数学假设 | $F$ 为精确且逐终时可达的最小总代价函数，在可达终时集 $S$ 上凸。有效过程 $p$ 的终时 $T_p$ 为 $S$ 的内点，且 $F'(T_p)=d$。 |
| 数学结论 | $p$ 全局最优当且仅当 $J_\beta(p)=F(T_p)$ 且 $d=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.TimeProfile.optimal_iff_stationary`](../ILeanSafeAutonomyCBF/OptimalControl/PlanningTransfer.lean#L124) |
| 适用限制 | 导数为零只完成终时比较，仍须证明在同一终时选到了最优过程。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.1 节 · 终时局部最优与一阶变分

<a id="foc-051"></a>

### FOC-051 · 全局最优推出终时局部最优

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global optimality implies optimality near the terminal time |
| 来源 | [第 8.2.1 节 · 终时局部最优与一阶变分（项目补充定理）](Chapter8Coverage.md#variation) |
| 数学假设 | $p$ 已在实际有效域上达到全局最优。 |
| 数学结论 | 存在正半径，使终时落在邻域内的所有有效过程均不能改善 $p$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.IsOptimal.timeLocal`](../ILeanSafeAutonomyCBF/OptimalControl/TimeVariation.lean#L28) |
| 适用限制 | 邻域只限制终止时间，对状态或输入没有额外的距离限制。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-052"></a>

### FOC-052 · 终时局部最优的同终时比较

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Comparison on a common horizon from time-local optimality |
| 来源 | [第 8.2.1 节 · 终时局部最优与一阶变分（项目补充定理）](Chapter8Coverage.md#variation) |
| 数学假设 | $p$ 在终时邻域内最优，$q$ 有效且与其同终时。 |
| 数学结论 | $J_\beta(p)\le J_\beta(q)$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.TimeLocal.sameTime`](../ILeanSafeAutonomyCBF/OptimalControl/TimeVariation.lean#L31) |
| 适用限制 | 需知同一模型、同一权重和相同终时。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-053"></a>

### FOC-053 · 沿双侧可行族的一阶必要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Vanishing first variation along a two-sided feasible family |
| 来源 | [第 8.2.1 节 · 终时局部最优与一阶变分（项目补充定理）](Chapter8Coverage.md#variation) |
| 数学假设 | $p$ 终时局部最优。实参数族在中心邻域内有效、终时在中心连续，中心的终时和代价与 $p$ 相同，总代价沿该族有导数 $d$。 |
| 数学结论 | $d=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.TimeLocal.variation_zero`](../ILeanSafeAutonomyCBF/OptimalControl/TimeVariation.lean#L38) |
| 适用限制 | 导数须独立计算。单侧可行时不能套用双侧驻值结论。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.1 节 · 单位位移问题的固定终时化简与必要性

<a id="foc-054"></a>

### FOC-054 · 匀速单位位移的有效性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Validity of the constant-speed unit trip |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | 单积分器，$C=u^2+r(t)$，$r$ 非负连续，$T>0$ 且 $1/T\le c$，输入上界为 $c$。 |
| 数学结论 | 匀速轨迹 $x=t/T$ 满足硬约束且运行代价可积。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.valid_trip`](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticTrip.lean#L57) |
| 适用限制 | 模型固定初态为 0、目标为 1，状态盒为 $[-2,2]$，安全输出为 $x+1$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-055"></a>

### FOC-055 · 匀速过程的精确总代价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact cost of the constant-speed trip |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | $r$ 非负连续，终时 $T>0$。 |
| 数学结论 | 匀速过程代价为 $F(T)=\beta T+1/T+\int_0^T r(t)\,dt$。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.cost_trip`](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticTrip.lean#L74) |
| 适用限制 | 恒等式不要求匀速控制满足输入盒。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-056"></a>

### FOC-056 · 任意可行过程的平均速度上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Mean-speed bound for every feasible trip |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | 该单积分器模型中 $p$ 满足全部硬约束。 |
| 数学结论 | 由中值定理得 $1/T_p\le c$。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.mean_le_cap`](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticTrip.lean#L86) |
| 适用限制 | 只要求区间经典解，不要求输入恒定或代价可积。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-057"></a>

### FOC-057 · 任意有效过程的固定终时代价下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lower bound at the realized horizon |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | $r$ 非负连续，$p$ 为任意有效单位位移过程。 |
| 数学结论 | $F(T_p)\le J_\beta(p)$，对时变输入同样成立。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.value_le`](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticTrip.lean#L127) |
| 适用限制 | 使用平方运行项和固定端点。该式本身不比较不同终时。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-058"></a>

### FOC-058 · 终时局部最优强制全段匀速

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A locally optimal horizon forces constant speed throughout |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | $r$ 非负连续，$p$ 在终时邻域内对所有有效过程最优，$0\le t\le T_p$。 |
| 数学结论 | $x(t)=t/T_p$ 且 $u(t)=1/T_p$。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.timeLocal_path`](../ILeanSafeAutonomyCBF/OptimalControl/QuadraticTrip.lean#L174) |
| 适用限制 | 含两个端点，未另设输入连续性。区间外的函数取值不受约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-059"></a>

### FOC-059 · 单位位移问题的线性模型

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Linear model of the unit trip |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | 非负附加代价 $r$，任意输入上界 $c$。 |
| 数学结论 | 标称漂移与输入映射分别对应 $A=0$、$B=I$。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.linear`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L28) |
| 适用限制 | 模型本身线性，未进行近似替换。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-060"></a>

### FOC-060 · 匀速过程的严格路径约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict path inequalities on an interior trip |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | $T>0$ 且 $1/T<c$，附加代价非负。 |
| 数学结论 | 匀速轨迹在整个闭段满足严格的输入、状态与安全不等式。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.inactive_trip`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L32) |
| 适用限制 | 严格性不涉及硬终端等式。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-061"></a>

### FOC-061 · 单位位移的精确可达终时及最优值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainable horizons and exact value profile |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | $r$ 非负连续，权重 $\beta$ 及上界 $c$ 给定。 |
| 数学结论 | 有效终时恰为 $T>0$ 且 $1/T\le c$，每个这样的终时上最小总代价为 $F(T)$。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.profile`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L45) |
| 适用限制 | 当 $c\le0$ 时终时集合为空。得到剖面不保证其在所有终时上取到最小值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-062"></a>

### FOC-062 · 固定终时最优值的导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative of the time profile for the unit trip |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | $r$ 连续，$T>0$。 |
| 数学结论 | $F'(T)=\beta+r(T)-(1/T)^2$。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.hasDerivAt_value`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L50) |
| 适用限制 | 这是匀速公式的导数。用作最优值时另核查可达域。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-063"></a>

### FOC-063 · 内点自由终时的平衡等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Free-time balance at an interior trip |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | $r$ 非负连续，过程终时局部最优且 $1/T_p<c$。 |
| 数学结论 | 由匀速过程的双侧变分得 $\beta+r(T_p)=(1/T_p)^2$。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.time_balance`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L67) |
| 适用限制 | 在最短可达时刻只保证单侧导数符号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-064"></a>

### FOC-064 · 匀速候选的简化极值方程

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reduced extremal equations on a balanced trip |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | 在非负附加代价模型中满足 $\beta+r(T)=(1/T)^2$。 |
| 数学结论 | 匀速候选满足简化极值方程，协态与终端乘子均为 $-2/T$。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.extremal_trip`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L100) |
| 适用限制 | 纯等式判据不检查时长或输入上界，无从单独保证可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-065"></a>

### FOC-065 · 内点终时局部最优推出极值方程

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Interior time-local optimality implies the extremal equations |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | 单位位移问题中 $p$ 终时局部最优，$r$ 非负连续，$1/T_p<c$。 |
| 数学结论 | 原过程满足协态方程、控制驻值、终端横截及协态边界条件，取常协态 $-2/T_p$。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.timeLocal_extremal`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L107) |
| 适用限制 | 针对单积分器和平方输入代价，未证明一般非线性系统的极小值原理。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-066"></a>

### FOC-066 · 全局最优过程的饱和或极值条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | A necessary alternative between saturation and extremality |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | 单位位移问题中 $r$ 非负连续，给定 $c,\beta$。 |
| 数学结论 | 每个全局最优过程均满足 $1/T_p=c$ 或上述简化极值方程。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.necessary`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L115) |
| 适用限制 | 可用于筛选。使用 `Necessary.optimal_iff` 仍须提供取到性与候选间比较。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-067"></a>

### FOC-067 · 单位时间匀速全局最优

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global optimality of the unit-speed trip |
| 来源 | [第 8.2.1 节 · 单位位移问题的固定终时化简与必要性（项目补充定理）](Chapter8Coverage.md#stationarity) |
| 数学假设 | $r=0$，$\beta=1$，$c\ge1$。 |
| 数学结论 | $T=1,\ u=1$ 的轨迹达到全局最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.unit_optimal`](../ILeanSafeAutonomyCBF/OptimalControl/TripStationarity.lean#L124) |
| 适用限制 | 包括恰好饱和的 $c=1$ 和严格内点的 $c>1$。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.1 节 · 单侧变分与输入饱和

<a id="foc-068"></a>

### FOC-068 · 单侧终时变分的非负导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative derivative from right-hand variations |
| 来源 | [第 8.2.1 节 · 单侧变分与输入饱和（项目补充定理）](Chapter8Coverage.md#saturation) |
| 数学假设 | $r$ 非负连续，单位位移过程在终时邻域内最优。 |
| 数学结论 | 延长终时仍可行，故 $\beta+r(T_p)-(1/T_p)^2\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.right_balance`](../ILeanSafeAutonomyCBF/OptimalControl/TripBoundary.lean#L27) |
| 适用限制 | 此结论包含饱和情形，导数可以严格为正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-069"></a>

### FOC-069 · 由终时变分构造上界互补乘子

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Upper input complementarity from time variations |
| 来源 | [第 8.2.1 节 · 单侧变分与输入饱和（项目补充定理）](Chapter8Coverage.md#saturation) |
| 数学假设 | $r$ 非负连续，单位位移过程终时局部最优。 |
| 数学结论 | 令 $\mu=T_p F'(T_p)$，则 $\mu\ge0$、$1/T_p-c\le0$ 且二者乘积为零。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.upper_slack`](../ILeanSafeAutonomyCBF/OptimalControl/TripBoundary.lean#L51) |
| 适用限制 | 等号约束激活不强制乘子严格为正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-070"></a>

### FOC-070 · 含饱和弧的增广哈密顿必要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Augmented Hamiltonian conditions including saturation |
| 来源 | [第 8.2.1 节 · 单侧变分与输入饱和（项目补充定理）](Chapter8Coverage.md#saturation) |
| 数学假设 | $r$ 非负连续，单位位移过程终时局部最优。 |
| 数学结论 | 取 $\mu=T_p F'(T_p)$，常协态为 $-2/T_p-\mu$。增广哈密顿函数在终点为零，全段满足互补、常协态导数为零、状态与控制偏导为零。 |
| Lean 声明 | [`SafeAutonomyCBF.QuadraticTrip.timeLocal_augmented`](../ILeanSafeAutonomyCBF/OptimalControl/TripBoundary.lean#L77) |
| 适用限制 | 仅输入上界可能活跃。没有推导一般纯状态约束的进入、退出或协态跳跃条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2 节 · 固定时域物理跟踪

<a id="foc-071"></a>

### FOC-071 · 从约束行提取受扰执行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Execution from supplied tracking rows |
| 来源 | [第 8.2.2 节 · 固定时域物理跟踪（项目补充定理）](Chapter8Coverage.md#physical822) |
| 数学假设 | 给定式 (8.8) 的行可行过程，扰动使用候选过程共有的信号。 |
| 数学结论 | 保留固定终时、相同初值和受扰动力学，取得 `Execution`。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Feasible.execution`](../ILeanSafeAutonomyCBF/OptimalControl/PhysicalTracking.lean#L45) |
| 适用限制 | 不能据此断言任意给定的约束行蕴含物理安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-072"></a>

### FOC-072 · 行可行过程的物理可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical feasibility for a row-feasible path |
| 来源 | [第 8.2.2 节 · 固定时域物理跟踪（项目补充定理）](Chapter8Coverage.md#physical822) |
| 数学假设 | 执行已满足 `Tracking.Feasible`，包括状态域、状态盒、输入盒与给定行。 |
| 数学结论 | 它满足式 (8.15) 的物理约束，当且仅当各原始安全函数在执行区间非负。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Feasible.physical_iff`](../ILeanSafeAutonomyCBF/OptimalControl/PhysicalTracking.lean#L48) |
| 适用限制 | 这里直接检查原始安全函数，没有从行名称推导安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-073"></a>

### FOC-073 · 物理最优解在约束行下的保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Restriction of a physical optimum |
| 来源 | [第 8.2.2 节 · 固定时域物理跟踪（项目补充定理）](Chapter8Coverage.md#physical822) |
| 数学假设 | 所有行可行过程都物理可行，且给定物理最优解满足各行。 |
| 数学结论 | 该过程在给定行的竞争域上也最优。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.PhysicalOptimum.restrict`](../ILeanSafeAutonomyCBF/OptimalControl/PhysicalTracking.lean#L53) |
| 适用限制 | 要求积分目标和参考映射相同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-074"></a>

### FOC-074 · 有共同见证时的物理最优性迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer via an accepted physical minimizer |
| 来源 | [第 8.2.2 节 · 固定时域物理跟踪（项目补充定理）](Chapter8Coverage.md#physical822) |
| 数学假设 | 候选在行约束下最优，另有一个物理最优解也通过各行。 |
| 数学结论 | 候选物理最优当且仅当它自身物理可行。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.IsOptimal.physical_iff`](../ILeanSafeAutonomyCBF/OptimalControl/PhysicalTracking.lean#L58) |
| 适用限制 | 仅知道物理最优解存在不足以保证该解被行域接受。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-075"></a>

### FOC-075 · 有零代价见证的最优跟踪判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact tracking given a zero-cost witness |
| 来源 | [第 8.2.2 节 · 固定时域物理跟踪（项目补充定理）](Chapter8Coverage.md#physical822) |
| 数学假设 | 候选与见证物理可行、代价可积，见证代价为零，候选的输入误差在闭区间连续。 |
| 数学结论 | 候选物理最优当且仅当逐时控制等于在该过程实际状态上求值的参考输入。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Physical.optimal_iff_exact`](../ILeanSafeAutonomyCBF/OptimalControl/PhysicalTracking.lean#L65) |
| 适用限制 | 没有推出状态等于规划轨迹或终点等于规划目标。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性

<a id="foc-076"></a>

### FOC-076 · 指数控制参考在一致点的取值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential input reference at agreement |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 有限指标族，计划状态与实际状态相同。 |
| 数学结论 | 式 (8.17) 的指数因子为一，保留原输入。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.expControl_self`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L49) |
| 适用限制 | 原书要求宽度为正，此代数化简无需利用正性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-077"></a>

### FOC-077 · 加性控制参考在一致点的取值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Additive input reference at agreement |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 计划与测量一致，增益列与控制同型。 |
| 数学结论 | 式 (8.19) 的修正项为零。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.affineControl_self`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L52) |
| 适用限制 | 一致点恒等不保证闭环稳定。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-078"></a>

### FOC-078 · 指数控制严格减小的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact sign criterion for exponential feedback |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 控制为实数，记指数为 $L$、原控制为 $u$。 |
| 数学结论 | 式 (8.17) 严格减小控制当且仅当 $L>0,u<0$ 或 $L<0,u>0$。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.expControl_lt_iff`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L60) |
| 适用限制 | 该结论逐分量使用，零输入不能严格减小。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-079"></a>

### FOC-079 · 同向偏差下的负指数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Negative exponent for one-sided deviations |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 非空有限族，宽度为正，所有测量分量严格高于计划值。 |
| 数学结论 | 加权误差之和严格为负。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.logGain_neg`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L66) |
| 适用限制 | 混合符号需另行比较幅值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-080"></a>

### FOC-080 · 同向偏差下加性反馈的方向

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Direction of scalar additive feedback |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 非空有限族，实增益均正，各计划分量严格低于测量值。 |
| 数学结论 | 式 (8.19) 的参考输入严格小于原标量控制。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.affineControl_lt`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L70) |
| 适用限制 | 没有要求原控制为正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-081"></a>

### FOC-081 · 比值和控制参考的一致点倍数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Diagonal factor of the ratio sum |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 所选测量分量均非零且计划状态与测量一致。 |
| 数学结论 | 式 (8.18) 返回 $n$ 倍原控制，$n$ 为所选指标数。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.ratioControl_self`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L76) |
| 适用限制 | 原式为求和，未除以维数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-082"></a>

### FOC-082 · 比值和控制参考保持原输入的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | When the ratio sum fixes an input |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 在一致点上，参与比值运算的分母非零。 |
| 数学结论 | 保留输入当且仅当 $n=1$ 或原输入为零。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.ratioControl_consistent_iff`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L82) |
| 适用限制 | 条件适用于实向量空间，零输入属于退化情形。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-083"></a>

### FOC-083 · 均值控制参考的一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Consistency of mean-ratio input feedback |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 一致点处所选分母非零，空集约定回退至原输入。 |
| 数学结论 | 以算术平均代替求和后参考控制等于原输入。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.meanControl_self`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L88) |
| 适用限制 | 均值是单列的修正构造。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-084"></a>

### FOC-084 · 正分量下均值控制的严格下降

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict decrease for positive ratio denominators |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 非空有限族，测量分量均正且逐项严格高于计划值，原控制为正。 |
| 数学结论 | 比值均值反馈严格减小原控制。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.meanControl_lt`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L98) |
| 适用限制 | 部分项反向或分母变号时不作该推断。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-085"></a>

### FOC-085 · 指数状态参考的一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exponential state reference at agreement |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 两状态相同，求和指标排除跟踪分量 $k$。 |
| 数学结论 | 式 (8.21) 保留 $x_k^*$，其余指标为空时亦然。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.expState_self`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L118) |
| 适用限制 | 一致性不蕴含误差输入系数非零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-086"></a>

### FOC-086 · 比值和状态参考的一致点倍数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Diagonal factor for the ratio state reference |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | $k$ 在指标族内，排除它以后分母非零，计划与实际状态一致。 |
| 数学结论 | 式 (8.22) 返回 $(n-1)x_k^*$。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.ratioState_self`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L123) |
| 适用限制 | 当 $n=1$ 时求和为空，返回零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-087"></a>

### FOC-087 · 比值和状态参考保持分量的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | When the ratio state reference fixes its component |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 一致点上 $k$ 属于全族，其余分母均非零。 |
| 数学结论 | 保留该分量当且仅当 $n=2$ 或 $x_k^*=0$。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.ratioState_consistent_iff`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L127) |
| 适用限制 | 排除自身后，应按剩余指标数判断。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-088"></a>

### FOC-088 · 均值状态参考与空集回退

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Consistent mean state reference with fallback |
| 来源 | [第 8.2.2 节及第 8.2.2.1 节 · 参考构造与一致性（项目补充定理）](Chapter8Coverage.md#feedback822) |
| 数学假设 | 实际与计划一致，排除 $k$ 后参与计算的分母均非零。 |
| 数学结论 | 剩余分量取比值均值，空集回退至计划分量，两种情形均保持 $x_k^*$。 |
| Lean 声明 | [`SafeAutonomyCBF.FeedbackReference.meanState_self`](../ILeanSafeAutonomyCBF/OptimalControl/FeedbackReference.lean#L132) |
| 适用限制 | 该构造不为非空族中的零分母补定义。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.1 节 · 时变参考与受扰导数

<a id="foc-089"></a>

### FOC-089 · 扰动在误差动力学中的投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection of the disturbance onto the error |
| 来源 | [第 8.2.2.1 节 · 时变参考与受扰导数（项目补充定理）](Chapter8Coverage.md#moving822) |
| 数学假设 | 以 $p=(t,x)$ 表示时空点，$L$ 是线性输出，$R$ 是时变参考。 |
| 数学结论 | `perturbation` 等于 `stateRow` 作用于 $w$，即 $(L-D_x R)w$。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingTarget.perturbation_eq`](../ILeanSafeAutonomyCBF/OptimalControl/TrackingDerivative.lean#L44) |
| 适用限制 | 算子代数恒等式。解释为真实导数时需可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-090"></a>

### FOC-090 · 有效扰动的算子范数界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Operator bound for the effective disturbance |
| 来源 | [第 8.2.2.1 节 · 时变参考与受扰导数（项目补充定理）](Chapter8Coverage.md#moving822) |
| 数学假设 | 给定输出、参考、时空点与物理扰动。 |
| 数学结论 | 有效标量扰动的绝对值至多为 $\lVert L-D_xR\rVert\,\lVert w\rVert$。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingTarget.perturbation_le`](../ILeanSafeAutonomyCBF/OptimalControl/TrackingDerivative.lean#L47) |
| 适用限制 | 该上界未要求扰动与输入通道匹配。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-091"></a>

### FOC-091 · 名义误差导数的输入仿射分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine input decomposition of the nominal error rate |
| 来源 | [第 8.2.2.1 节 · 时变参考与受扰导数（项目补充定理）](Chapter8Coverage.md#moving822) |
| 数学假设 | 控制仿射系统，固定时空点和参考。 |
| 数学结论 | 名义速率等于零输入速率加 $(L-D_xR)g(x)u$。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingTarget.nominal_affine`](../ILeanSafeAutonomyCBF/OptimalControl/TrackingDerivative.lean#L52) |
| 适用限制 | 讨论误差导数，平方误差的输入系数还需乘以 $2y$。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-092"></a>

### FOC-092 · 反馈参考下控制系数非零的充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Noncancellation of the input coefficient |
| 来源 | [第 8.2.2.1 节 · 时变参考与受扰导数（项目补充定理）](Chapter8Coverage.md#moving822) |
| 数学假设 | 固定系统、线性输出和反馈参考。 |
| 数学结论 | 误差输入系数非零当且仅当 $Lg(x)\ne D_xR\,g(x)$。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingTarget.inputRow_ne_zero_iff`](../ILeanSafeAutonomyCBF/OptimalControl/TrackingDerivative.lean#L63) |
| 适用限制 | 这是点态判据，不能替代全域相对阶检查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-093"></a>

### FOC-093 · 名义误差导数中的时间与状态偏导

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Time and state partials of the nominal error rate |
| 来源 | [第 8.2.2.1 节 · 时变参考与受扰导数（项目补充定理）](Chapter8Coverage.md#moving822) |
| 数学假设 | 参考在所考察的时空点可微。 |
| 数学结论 | 对 $v=f(x)+g(x)u$，名义误差速率为 $Lv-\partial_tR-D_xR\,v$。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingTarget.nominal_partials`](../ILeanSafeAutonomyCBF/OptimalControl/TrackingDerivative.lean#L73) |
| 适用限制 | 参考不依赖实际状态时仍须保留时间项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-094"></a>

### FOC-094 · 规划与反馈联合参考的链式法则

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Chain rule for plan-dependent feedback |
| 来源 | [第 8.2.2.1 节 · 时变参考与受扰导数（项目补充定理）](Chapter8Coverage.md#moving822) |
| 数学假设 | 规划状态 $z$ 在 $t$ 有导数 $v$，反馈函数 $F$ 在 $(z(t),x)$ 可微。 |
| 数学结论 | $R(t,x)=F(z(t),x)$ 可微，沿 $(1,d)$ 的导数为 $DF(z(t),x)(v,d)$。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingTarget.feedback_rate`](../ILeanSafeAutonomyCBF/OptimalControl/TrackingDerivative.lean#L82) |
| 适用限制 | 此构造使用规划曲线在该点的通常导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-095"></a>

### FOC-095 · 沿受扰解的真实跟踪误差导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Tracking error derivative along a disturbed solution |
| 来源 | [第 8.2.2.1 节 · 时变参考与受扰导数（项目补充定理）](Chapter8Coverage.md#moving822) |
| 数学假设 | 已有给定时间域上的实际解，时空参考在所考察点可微。 |
| 数学结论 | 误差的区间导数为名义速率加有效扰动。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingTarget.along`](../ILeanSafeAutonomyCBF/OptimalControl/TrackingDerivative.lean#L97) |
| 适用限制 | 不要求控制可微，不提供解存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-096"></a>

### FOC-096 · 沿受扰解的平方误差导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Squared error derivative along a disturbed solution |
| 来源 | [第 8.2.2.1 节 · 时变参考与受扰导数（项目补充定理）](Chapter8Coverage.md#moving822) |
| 数学假设 | 在同一实际解和可微参考下，$V=y^2$。 |
| 数学结论 | 沿解的区间导数为 $2y(v+d)$，$v$ 是名义误差速率，$d$ 是有效扰动。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingTarget.along_sq`](../ILeanSafeAutonomyCBF/OptimalControl/TrackingDerivative.lean#L111) |
| 适用限制 | 必须使用沿解导数，见[反例 171](Assumptions.md#frozen-target-171)。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.1 节 · 松弛与扰动的误差界

<a id="foc-097"></a>

### FOC-097 · 对称扰动区间的精确鲁棒裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact robust margin for a symmetric rate interval |
| 来源 | [第 8.2.2.1 节 · 松弛与扰动的误差界（项目补充定理）](Chapter8Coverage.md#estimate822) |
| 数学假设 | $W\ge0$，允许标量误差速率扰动取遍 $[-W,W]$。 |
| 数学结论 | 对所有允许值满足 $2y(v+d)+\epsilon y^2\le\delta$，当且仅当名义左端加 $2\lvert y\rvert W$ 后仍不超过松弛量。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingError.robust_iff`](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L30) |
| 适用限制 | 若物理可达扰动仅覆盖子集，使用整个区间可能保守。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-098"></a>

### FOC-098 · 名义软约束下的有限时域误差界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-horizon estimate for a nominal soft row |
| 来源 | [第 8.2.2.1 节 · 松弛与扰动的误差界（项目补充定理）](Chapter8Coverage.md#estimate822) |
| 数学假设 | 闭区间上 $y'=v+d$，名义软行成立，$\delta\le B$，$\lvert d\rvert\le W$，$0<\eta<\epsilon$。 |
| 数学结论 | 平方误差满足指数包络，衰减率 $\epsilon-\eta$，常数项 $B+W^2/\eta$。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingError.nominal_bound`](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L64) |
| 适用限制 | $\eta$ 需严格位于两端之间，结论针对给定区间。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-099"></a>

### FOC-099 · 鲁棒软约束下的有限时域误差界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-horizon estimate for a robust soft row |
| 来源 | [第 8.2.2.1 节 · 松弛与扰动的误差界（项目补充定理）](Chapter8Coverage.md#estimate822) |
| 数学假设 | 闭区间上 $y'=v+d$，包含 $2\lvert y\rvert W$ 的软行成立，$\delta\le B$，$\lvert d\rvert\le W$，$\epsilon>0$。 |
| 数学结论 | 平方误差满足衰减率 $\epsilon$、常数项 $B$ 的指数包络。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingError.robust_bound`](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L81) |
| 适用限制 | 裕量可能增加所需松弛量，未断言约束可执行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-100"></a>

### FOC-100 · 消逝扰动与松弛下的名义跟踪收敛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nominal tracking with vanishing slack and disturbance |
| 来源 | [第 8.2.2.1 节 · 松弛与扰动的误差界（项目补充定理）](Chapter8Coverage.md#estimate822) |
| 数学假设 | 在 $[a,\infty)$ 上有误差导数分解及正衰减率的名义软行，$\delta,d$ 均趋零。 |
| 数学结论 | 标量误差趋于零。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingError.nominal_tendsto`](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L105) |
| 适用限制 | 不能由有限规划时域直接调用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-101"></a>

### FOC-101 · 消逝松弛下的鲁棒跟踪收敛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust tracking with vanishing slack |
| 来源 | [第 8.2.2.1 节 · 松弛与扰动的误差界（项目补充定理）](Chapter8Coverage.md#estimate822) |
| 数学假设 | 在 $[a,\infty)$ 上有误差导数分解及正衰减率的鲁棒软行，$\lvert d\rvert\le W$，松弛趋零。 |
| 数学结论 | 即使有效扰动不衰减，误差也趋零。 |
| Lean 声明 | [`SafeAutonomyCBF.MovingError.robust_tendsto`](../ILeanSafeAutonomyCBF/CLF/MovingError.lean#L117) |
| 适用限制 | 须能在全时域内维持相应的鲁棒行。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.1 节 · 实际执行及规划分量估计

<a id="foc-102"></a>

### FOC-102 · 软跟踪输入集合的全称扰动判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Universal disturbance criterion for a tracking input |
| 来源 | [第 8.2.2.1 节 · 实际执行及规划分量估计（项目补充定理）](Chapter8Coverage.md#soft822) |
| 数学假设 | 固定系统、输出、可取输入和时空点，$W\ge0$。 |
| 数学结论 | 输入属于 `softInputs` 当且仅当对每个幅值至多为 $W$ 的标量扰动均满足平方误差软行。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.mem_softInputs_iff`](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L43) |
| 适用限制 | 该集合仅描述一条软约束。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-103"></a>

### FOC-103 · 由物理扰动界推出误差速率界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Effective rate budget from a physical norm bound |
| 来源 | [第 8.2.2.1 节 · 实际执行及规划分量估计（项目补充定理）](Chapter8Coverage.md#soft822) |
| 数学假设 | $\lVert w\rVert\le M$，$\lVert L-D_x R\rVert M\le W$。 |
| 数学结论 | 有效扰动的绝对值不超过 $W$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.effective_bound`](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L51) |
| 适用限制 | 沿轨迹使用时要在整个比较区间验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-104"></a>

### FOC-104 · 受扰实际执行的名义跟踪估计

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nominal tracking estimate on a physical execution |
| 来源 | [第 8.2.2.1 节 · 实际执行及规划分量估计（项目补充定理）](Chapter8Coverage.md#soft822) |
| 数学假设 | 给定执行、前缀区间上可微参考、不含裕量的软行、松弛上界 $B$、有效扰动界 $W$ 和 $0<\eta<\epsilon$。 |
| 数学结论 | 由模型初值出发，任意已验证前缀的终点平方误差不超过参数 $(\epsilon-\eta,B+W^2/\eta)$ 的指数包络。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Execution.nominal_estimate`](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L57) |
| 适用限制 | 只用受扰解和软行，不以状态盒、硬安全或最优性作假设。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-105"></a>

### FOC-105 · 受扰实际执行的鲁棒跟踪估计

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust tracking estimate on a physical execution |
| 来源 | [第 8.2.2.1 节 · 实际执行及规划分量估计（项目补充定理）](Chapter8Coverage.md#soft822) |
| 数学假设 | 给定执行、前缀上可微参考、含裕量的软行、松弛上界 $B$、有效扰动界 $W$ 和 $\epsilon>0$。 |
| 数学结论 | 由模型初值出发，终点平方误差满足参数 $(\epsilon,B)$ 的指数包络。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Execution.robust_estimate`](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L76) |
| 适用限制 | 仅在采样时刻验证软行不满足全段假设。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-106"></a>

### FOC-106 · 从反馈参考误差到规划分量误差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Planned component error from feedback tracking |
| 来源 | [第 8.2.2.1 节 · 实际执行及规划分量估计（项目补充定理）](Chapter8Coverage.md#soft822) |
| 数学假设 | 跟踪反馈参考的平方误差至多为 $b$，参考与规划分量的绝对偏差至多为 $r$。 |
| 数学结论 | 实际输出与规划分量的绝对偏差至多为 $\sqrt b+r$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.plan_error_le`](../ILeanSafeAutonomyCBF/OptimalControl/SoftTracking.lean#L94) |
| 适用限制 | 仅控制单分量，不推出整个状态到达目标。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.2 节 · 逐层扰动与比较

<a id="foc-107"></a>

### FOC-107 · 闭球上末层扰动裕量的精确判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact margin over a norm ball |
| 来源 | [第 8.2.2.2 节 · 逐层扰动与比较（项目补充定理）](Chapter8Coverage.md#disturbed8222) |
| 数学假设 | 连续线性泛函 $L$，半径 $M\ge0$。 |
| 数学结论 | $\Vert L\Vert M\le r$ 当且仅当对所有 $\Vert z\Vert \le M$ 都有 $r+Lz\ge0$。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.margin_iff_forall_add_nonneg`](../ILeanSafeAutonomyCBF/HOCBF/Disturbed.lean#L27) |
| 适用限制 | 针对一个线性扰动投影，含零半径，无需范数取到。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-108"></a>

### FOC-108 · 高阶递推的受扰总导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Disturbed total derivative at each level |
| 来源 | [第 8.2.2.2 节 · 逐层扰动与比较（项目补充定理）](Chapter8Coverage.md#disturbed8222) |
| 数学假设 | 第 $i$ 层在当前时空点可微，动力学加上 $w(t)$。 |
| 数学结论 | 该层的总导数加增益等于下一层、控制项及 $D_x\psi_i w$ 之和。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbf_totalDerivative_disturbed`](../ILeanSafeAutonomyCBF/HOCBF/Disturbed.lean#L59) |
| 适用限制 | 低层的扰动项也须检查。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-109"></a>

### FOC-109 · 按实际投影保持高阶交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Region preservation with actual projections |
| 来源 | [第 8.2.2.2 节 · 逐层扰动与比较（项目补充定理）](Chapter8Coverage.md#disturbed8222) |
| 数学假设 | 给定受扰解，初始各层非负，各层可微，低层控制系数为零，负半轴增益非正，低层投影非负且修正末行非负。 |
| 数学结论 | 整个闭区间内所有受约束层非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbf_mem_on_disturbed`](../ILeanSafeAutonomyCBF/HOCBF/Disturbed.lean#L75) |
| 适用限制 | 零阶交集为空条件，提取物理安全需正阶。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-110"></a>

### FOC-110 · 按时变范数界保持高阶交集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Region preservation with a varying disturbance radius |
| 来源 | [第 8.2.2.2 节 · 逐层扰动与比较（项目补充定理）](Chapter8Coverage.md#disturbed8222) |
| 数学假设 | 沿用实际投影比较的初值、正则、低层及符号条件，末行留出梯度范数乘扰动半径的裕量，实际扰动满足界。 |
| 数学结论 | 沿给定受扰解保持各层非负。 |
| Lean 声明 | [`SafeAutonomyCBF.ControlAffineSystem.hocbf_mem_on_disturbed_of_norm`](../ILeanSafeAutonomyCBF/HOCBF/Disturbed.lean#L117) |
| 适用限制 | 只收紧末行可能失效，见[反例 173](Assumptions.md#lower-noise-173)。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.2 节 · 三族标称硬约束

<a id="foc-111"></a>

### FOC-111 · 三族约束的指定阶数为正

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive orders of all hard rows |
| 来源 | [第 8.2.2.2 节 · 三族标称硬约束（项目补充定理）](Chapter8Coverage.md#hard8222) |
| 数学假设 | 安全函数和状态分量的指定阶数均严格为正。 |
| 数学结论 | 每行都有第零层，分量的两侧共用一个阶数。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.HardSpec.order_pos`](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean#L41) |
| 适用限制 | 指定阶数本身不证明相对阶。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-112"></a>

### FOC-112 · 严格正罚权保持增益类别

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive penalty preserves class K |
| 来源 | [第 8.2.2.2 节 · 三族标称硬约束（项目补充定理）](Chapter8Coverage.md#hard8222) |
| 数学假设 | 指定层原增益在非负半轴为 Class K，罚权严格正。 |
| 数学结论 | 乘罚权后的增益仍属该类。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.HardSpec.weighted_classK`](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean#L50) |
| 适用限制 | 负半轴延拓须另验。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-113"></a>

### FOC-113 · 单位线性配置的阶数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Order of the unit linear specification |
| 来源 | [第 8.2.2.2 节 · 三族标称硬约束（项目补充定理）](Chapter8Coverage.md#hard8222) |
| 数学假设 | 三族约束采用单位线性配置。 |
| 数学结论 | 所有指定阶数均为一。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.HardSpec.unitLinear_order`](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean#L65) |
| 适用限制 | 不保证控制系数非零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-114"></a>

### FOC-114 · 障碍族与物理不等式等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hard barriers and physical inequalities |
| 来源 | [第 8.2.2.2 节 · 三族标称硬约束（项目补充定理）](Chapter8Coverage.md#hard8222) |
| 数学假设 | 任意固定状态，状态盒由连续线性坐标给出。 |
| 数学结论 | 全体障碍非负恰好等价于原安全函数非负且满足上下界。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hardBarrier_iff`](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean#L77) |
| 适用限制 | 不含模型域及输入限制。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-115"></a>

### FOC-115 · 递推残差与原书展开的一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Agreement with the printed spatial expansion |
| 来源 | [第 8.2.2.2 节 · 三族标称硬约束（项目补充定理）](Chapter8Coverage.md#hard8222) |
| 数学假设 | 正阶，漂移与所需增益迭代在全空间逐项可微，评价点的末层输入系数等于原始领先系数。 |
| 数学结论 | 递推残差等于含全部低阶修正项的式 (8.24)–(8.26) 对应行。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hardValue_eq_printed`](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean#L119) |
| 适用限制 | 静态障碍，无扰动项。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-116"></a>

### FOC-116 · 零预算共同输入与原书三式等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero budget and the three printed inequalities |
| 来源 | [第 8.2.2.2 节 · 三族标称硬约束（项目补充定理）](Chapter8Coverage.md#hard8222) |
| 数学假设 | 每行满足展开假设（所需迭代全空间可微，评价点末层系数相同），半径为零。 |
| 数学结论 | 输入属于共同集合当且仅当满足输入盒与全部原书行。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.mem_hardInputs_zero_iff`](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean#L125) |
| 适用限制 | 不蕴含实际受扰安全，见[反例 172](Assumptions.md#hard-noise-172)。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-117"></a>

### FOC-117 · 一阶单位增益下的标称残差

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unit linear nominal residual |
| 来源 | [第 8.2.2.2 节 · 三族标称硬约束（项目补充定理）](Chapter8Coverage.md#hard8222) |
| 数学假设 | 一阶单位增益配置。 |
| 数学结论 | 标称残差为 $Db(f+gu)+b$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hardValue_unitLinear`](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean#L131) |
| 适用限制 | 公式取值不代替沿解可微性证明。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-118"></a>

### FOC-118 · 一阶扰动作用的状态导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | State derivative for first order disturbances |
| 来源 | [第 8.2.2.2 节 · 三族标称硬约束（项目补充定理）](Chapter8Coverage.md#hard8222) |
| 数学假设 | 一阶单位增益配置。 |
| 数学结论 | 收紧末行所用泛函就是 $Db$。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hardGradient_unitLinear`](../ILeanSafeAutonomyCBF/OptimalControl/HardRows.lean#L140) |
| 适用限制 | 时间不显含于障碍。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.2 节 · 沿受扰执行的安全性

<a id="foc-119"></a>

### FOC-119 · 共同输入的全称扰动判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | One input against all disturbances |
| 来源 | [第 8.2.2.2 节 · 沿受扰执行的安全性（项目补充定理）](Chapter8Coverage.md#safe8222) |
| 数学假设 | 给定状态、时刻及非负半径。 |
| 数学结论 | 共同集合成员等价于输入合法且同一输入对整个闭球的每个扰动同时满足全部末行。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.mem_hardInputs_iff_forall`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L29) |
| 适用限制 | 高阶低层未包含在这个点态判据中。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-120"></a>

### FOC-120 · 扰动半径与可行集反单调

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Antitonicity in the disturbance radius |
| 来源 | [第 8.2.2.2 节 · 沿受扰执行的安全性（项目补充定理）](Chapter8Coverage.md#safe8222) |
| 数学假设 | 固定行、状态与时刻，两个有序预算。 |
| 数学结论 | 较大预算的共同输入集包含于较小预算的集合。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hardInputs_antitone`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L36) |
| 适用限制 | 非负预算才有闭球含义。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-121"></a>

### FOC-121 · 低层投影在对称球上非负的条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative projection on a symmetric ball |
| 来源 | [第 8.2.2.2 节 · 沿受扰执行的安全性（项目补充定理）](Chapter8Coverage.md#safe8222) |
| 数学假设 | 正半径的全方向闭球与连续线性泛函。 |
| 数学结论 | 所有扰动投影都非负当且仅当该泛函为零。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.lower_projection_iff_zero`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L43) |
| 适用限制 | 只刻画这种逐层充分条件，受限方向可更宽松。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-122"></a>

### FOC-122 · 三族障碍函数的一阶可微性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Differentiability of hard barriers |
| 来源 | [第 8.2.2.2 节 · 沿受扰执行的安全性（项目补充定理）](Chapter8Coverage.md#safe8222) |
| 数学假设 | 安全函数为一阶连续可微，坐标为连续线性映射。 |
| 数学结论 | 三族障碍在全空间可微。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hardBarrier_differentiable`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L70) |
| 适用限制 | 高阶导数需另外验证。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-123"></a>

### FOC-123 · 单位线性配置的初始与正则证书

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First order chain from initial physical bounds |
| 来源 | [第 8.2.2.2 节 · 沿受扰执行的安全性（项目补充定理）](Chapter8Coverage.md#safe8222) |
| 数学假设 | 初始安全且在状态盒内，单位线性配置。 |
| 数学结论 | 得到全部初值、沿轨迹可微性、低层消项与符号条件。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.unitLinear_chain`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L77) |
| 适用限制 | 一阶没有更低的导数层。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-124"></a>

### FOC-124 · 由实际投影推出安全与状态上下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety and state limits from corrected rows |
| 来源 | [第 8.2.2.2 节 · 沿受扰执行的安全性（项目补充定理）](Chapter8Coverage.md#safe8222) |
| 数学假设 | 给定实际执行、高阶链条件、非负低层投影，末行按实际扰动修正后非负。 |
| 数学结论 | 整个执行区间内原始安全和状态上下界同时成立。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Execution.bounds_of_projected`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L103) |
| 适用限制 | 不预设输入合法，适合先证状态再证反馈幅值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-125"></a>

### FOC-125 · 给定扰动的物理可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical feasibility for the actual disturbance |
| 来源 | [第 8.2.2.2 节 · 沿受扰执行的安全性（项目补充定理）](Chapter8Coverage.md#safe8222) |
| 数学假设 | 实际投影的沿解条件，另有输入盒和模型域。 |
| 数学结论 | 得到全部物理可行条件。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Execution.physical_of_projected`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L118) |
| 适用限制 | 不推出目标最优性或解存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-126"></a>

### FOC-126 · 时变预算下的物理可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical feasibility under a varying norm bound |
| 来源 | [第 8.2.2.2 节 · 沿受扰执行的安全性（项目补充定理）](Chapter8Coverage.md#safe8222) |
| 数学假设 | 实际执行在模型域内，初始各层非负，沿解逐层可微，低层控制消去，增益在负半轴非正，低层扰动投影非负，扰动受界且所用共同输入满足预算。 |
| 数学结论 | 全程安全、状态合法、输入合法。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Execution.physical_of_hardInputs`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L128) |
| 适用限制 | 对给定解成立，未将点态可行转成反馈存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-127"></a>

### FOC-127 · 无扰动时原书三式的沿解安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety from the printed rows without disturbance |
| 来源 | [第 8.2.2.2 节 · 沿受扰执行的安全性（项目补充定理）](Chapter8Coverage.md#safe8222) |
| 数学假设 | 实际执行的扰动为零，满足高阶链、模型域、逐行展开条件、输入盒和全部原书行。 |
| 数学结论 | 实际执行属于物理可行域。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Execution.physical_of_printed`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L138) |
| 适用限制 | 仅从初值安全不能推出高阶初值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-128"></a>

### FOC-128 · 一阶单位增益下的受扰执行安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First order physical safety with unit gains |
| 来源 | [第 8.2.2.2 节 · 沿受扰执行的安全性（项目补充定理）](Chapter8Coverage.md#safe8222) |
| 数学假设 | 给定实际执行，初始安全且满足盒约束，状态在模型域，实际扰动受界，控制满足共同收紧行。 |
| 数学结论 | 沿整个给定区间满足原始安全及物理限制。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Execution.physical_of_unitLinear`](../ILeanSafeAutonomyCBF/OptimalControl/HardSafety.lean#L154) |
| 适用限制 | 不要求事先知道状态盒保持，不保证存在控制。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.2 节 · 共同输入与可行性

<a id="foc-129"></a>

### FOC-129 · 标量有界输入的同时可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Bounded scalar intersection criterion |
| 来源 | [第 8.2.2.2 节 · 共同输入与可行性（项目补充定理）](Chapter8Coverage.md#joint8222) |
| 数学假设 | 任意指标族的标量仿射行及有界闭区间。 |
| 数学结论 | 共同输入存在等价于区间有序、零斜率合法、各方向端点可行及所有异向行相容。 |
| Lean 声明 | [`SafeAutonomyCBF.scalar_intersection_iff`](../ILeanSafeAutonomyCBF/OptimalControl/ScalarIntersection.lean#L37) |
| 适用限制 | 可有无限行，不要求极端行取到。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-130"></a>

### FOC-130 · 含预算的标量共同可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Scalar feasibility with a shared budget |
| 来源 | [第 8.2.2.2 节 · 共同输入与可行性（项目补充定理）](Chapter8Coverage.md#joint8222) |
| 数学假设 | 各行左端为预算乘给定系数，右端为标量仿射函数。 |
| 数学结论 | 共同输入存在当且仅当区间有序，端点、零斜率及异向行对的预算不等式均成立。 |
| Lean 声明 | [`SafeAutonomyCBF.scalar_budget_iff`](../ILeanSafeAutonomyCBF/OptimalControl/ScalarIntersection.lean#L69) |
| 适用限制 | 代数上不限符号，范数解释需非负预算。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-131"></a>

### FOC-131 · 硬约束残差的仿射分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Affine decomposition of hard residuals |
| 来源 | [第 8.2.2.2 节 · 共同输入与可行性（项目补充定理）](Chapter8Coverage.md#joint8222) |
| 数学假设 | 固定配置、状态和时刻。 |
| 数学结论 | 残差为控制斜率作用于输入加零输入残差。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hardValue_affine`](../ILeanSafeAutonomyCBF/OptimalControl/HardFeasibility.lean#L28) |
| 适用限制 | 允许斜率退化。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-132"></a>

### FOC-132 · 非退化相对阶推出非零斜率

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonzero slope from relative degree |
| 来源 | [第 8.2.2.2 节 · 共同输入与可行性（项目补充定理）](Chapter8Coverage.md#joint8222) |
| 数学假设 | 评价点属于给定相对阶区域，阶数匹配，展开条件成立。 |
| 数学结论 | 对应的递推末行控制系数非零。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.hardSlope_ne_zero`](../ILeanSafeAutonomyCBF/OptimalControl/HardFeasibility.lean#L36) |
| 适用限制 | 不保证有界输入足够大。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-133"></a>

### FOC-133 · 三族硬约束的标量共同可行充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact feasibility of the scalar hard input set |
| 来源 | [第 8.2.2.2 节 · 共同输入与可行性（项目补充定理）](Chapter8Coverage.md#joint8222) |
| 数学假设 | 系统允许输入集为标量闭区间，取每行递推斜率、截距及投影范数。 |
| 数学结论 | 共同输入集非空等价于区间有序、退化行判据、两侧端点判据以及所有异向对的预算判据。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.scalar_hardInputs_iff`](../ILeanSafeAutonomyCBF/OptimalControl/HardFeasibility.lean#L43) |
| 适用限制 | 只判定当前时刻，不证明未来可行性。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.3 节 · 联合决策与共同输入

<a id="foc-134"></a>

### FOC-134 · 联合控制器的单点代价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Stage cost of a joint decision |
| 来源 | [第 8.2.2.3 节 · 联合决策与共同输入（项目补充定理）](Chapter8Coverage.md#rows8223) |
| 数学假设 | 在固定时刻和实际状态取参考输入及决策对。 |
| 数学结论 | 代价等于输入偏差范数平方与加权松弛平方之和。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_cost`](../ILeanSafeAutonomyCBF/Synthesis/OCBF.lean#L61) |
| 适用限制 | 参考可依赖状态，异轨迹须分别评价。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-135"></a>

### FOC-135 · 上界矩阵行与鲁棒硬约束等价

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust residual in upper half-space form |
| 来源 | [第 8.2.2.3 节 · 联合决策与共同输入（项目补充定理）](Chapter8Coverage.md#rows8223) |
| 数学假设 | 固定一条递推硬约束，使用末层状态梯度和给定预算。 |
| 数学结论 | 输入满足负斜率上界行，当且仅当标称末行不小于梯度范数乘预算。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.hardRow_iff`](../ILeanSafeAutonomyCBF/Synthesis/OCBF.lean#L64) |
| 适用限制 | 实际扰动解释另需范数界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-136"></a>

### FOC-136 · 联合控制器的硬输入集

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hard domain of the joint controller |
| 来源 | [第 8.2.2.3 节 · 联合决策与共同输入（项目补充定理）](Chapter8Coverage.md#rows8223) |
| 数学假设 | 所有硬行共用同一个输入和同一时刻的预算。 |
| 数学结论 | 点问题的硬域恰为输入盒与三族收紧行之交。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_hard`](../ILeanSafeAutonomyCBF/Synthesis/OCBF.lean#L72) |
| 适用限制 | 不要求该集合非空。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-137"></a>

### FOC-137 · 时变跟踪行的松弛下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Slack residual with moving reference |
| 来源 | [第 8.2.2.3 节 · 联合决策与共同输入（项目补充定理）](Chapter8Coverage.md#rows8223) |
| 数学假设 | 取输出误差、计及目标运动的标称误差导数及软预算。 |
| 数学结论 | 残差等于两倍误差乘标称导数，加指数衰减项和误差预算项。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_residual`](../ILeanSafeAutonomyCBF/Synthesis/OCBF.lean#L79) |
| 适用限制 | 代数展开成立，解释为实际导数还需目标可微和投影界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-138"></a>

### FOC-138 · 联合决策对的可行判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint feasibility of an input and slack |
| 来源 | [第 8.2.2.3 节 · 联合决策与共同输入（项目补充定理）](Chapter8Coverage.md#rows8223) |
| 数学假设 | 给定一个输入和一个实数松弛。 |
| 数学结论 | 可行等价于同一输入同时满足硬域及此松弛下的跟踪行。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/OCBF.lean#L90) |
| 适用限制 | 不能用不同的输入分别满足各行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-139"></a>

### FOC-139 · 自由松弛下的可行性充要条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Joint feasibility with free slack |
| 来源 | [第 8.2.2.3 节 · 联合决策与共同输入（项目补充定理）](Chapter8Coverage.md#rows8223) |
| 数学假设 | 只有跟踪行可松弛，松弛没有上界。 |
| 数学结论 | 存在可行决策对当且仅当硬输入集非空。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_isFeasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/OCBF.lean#L97) |
| 适用限制 | 若对松弛设上界，需重新检查软行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-140"></a>

### FOC-140 · 参考与零松弛的唯一性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique reference decision at zero slack |
| 来源 | [第 8.2.2.3 节 · 联合决策与共同输入（项目补充定理）](Chapter8Coverage.md#rows8223) |
| 数学假设 | 松弛权重严格为正，当前参考输入与零松弛联合可行。 |
| 数学结论 | 一个决策最优当且仅当它等于该参考输入与零松弛的组合。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_exact_unique`](../ILeanSafeAutonomyCBF/Synthesis/OCBF.lean#L102) |
| 适用限制 | 允许等号活跃，只保证当前时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.3 节 · 矩阵、松弛与取到性

<a id="foc-141"></a>

### FOC-141 · 联合矩阵的逐行等价性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Indexed matrix representation |
| 来源 | [第 8.2.2.3 节 · 矩阵、松弛与取到性（项目补充定理）](Chapter8Coverage.md#geometry8223) |
| 数学假设 | 对同一输入和松弛枚举输入双边界、跟踪行、安全行和状态双边界。 |
| 数学结论 | 联合可行当且仅当满足全部矩阵行。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_matrix_iff`](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L36) |
| 适用限制 | 等价性本身不要求行数有限。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-142"></a>

### FOC-142 · 零预算与印刷硬行的对应

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projection onto the printed hard rows |
| 来源 | [第 8.2.2.3 节 · 矩阵、松弛与取到性（项目补充定理）](Chapter8Coverage.md#geometry8223) |
| 数学假设 | 硬预算为零，每条硬约束在评价点满足展开条件。 |
| 数学结论 | 存在松弛的输入恰为同时满足输入盒与全部印刷硬行的输入。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_printed_iff`](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L49) |
| 适用限制 | 仍需递推与 Lie 展开一致，结论不含沿解安全。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-143"></a>

### FOC-143 · 正罚权下的最优松弛消元

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Optimal elimination of slack |
| 来源 | [第 8.2.2.3 节 · 矩阵、松弛与取到性（项目补充定理）](Chapter8Coverage.md#geometry8223) |
| 数学假设 | 松弛权重严格为正。 |
| 数学结论 | 决策最优当且仅当松弛取残差正部，输入在硬域内且使消元代价最小。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_optimal_iff`](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L55) |
| 适用限制 | 只消去一个无上界松弛。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-144"></a>

### FOC-144 · 零罚权排除整对唯一性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonuniqueness at zero slack penalty |
| 来源 | [第 8.2.2.3 节 · 矩阵、松弛与取到性（项目补充定理）](Chapter8Coverage.md#geometry8223) |
| 数学假设 | 松弛罚权等于零。 |
| 数学结论 | 不可能恰有一组最优决策对，已有解时可增大松弛而代价不变。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_not_unique_of_zero`](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L67) |
| 适用限制 | 不否定物理输入唯一。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-145"></a>

### FOC-145 · 紧输入集上的点态取到性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment on compact inputs |
| 来源 | [第 8.2.2.3 节 · 矩阵、松弛与取到性（项目补充定理）](Chapter8Coverage.md#geometry8223) |
| 数学假设 | 允许输入集紧，联合点问题可行。 |
| 数学结论 | 存在全局最优决策对。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_hasOptimum`](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L76) |
| 适用限制 | 不由任意坐标盒自动推断紧性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-146"></a>

### FOC-146 · 末层罚权的硬域单调性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Monotonicity in terminal barrier weights |
| 来源 | [第 8.2.2.3 节 · 矩阵、松弛与取到性（项目补充定理）](Chapter8Coverage.md#geometry8223) |
| 数学假设 | 各行阶数、低层加权增益、末层原增益及预算固定，末层原增益在当前层值处非负，逐行提高或保留末权。 |
| 数学结论 | 原硬输入集包含于调整后的硬输入集。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_terminal_mono`](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L83) |
| 适用限制 | 更改低层或增益为负时不能套用此方向。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-147"></a>

### FOC-147 · 有限维联合二次规划

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite quadratic program for joint control |
| 来源 | [第 8.2.2.3 节 · 矩阵、松弛与取到性（项目补充定理）](Chapter8Coverage.md#geometry8223) |
| 数学假设 | 输入空间是有限维实内积空间，输入、状态及安全行指标均有限。 |
| 数学结论 | 代价为二次函数，可行集由指定指标的仿射不等式给出。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_isQP`](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L131) |
| 适用限制 | 二次形式不蕴含可行。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-148"></a>

### FOC-148 · 正罚权下联合决策唯一取到

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Unique attained joint decision |
| 来源 | [第 8.2.2.3 节 · 矩阵、松弛与取到性（项目补充定理）](Chapter8Coverage.md#geometry8223) |
| 数学假设 | 实内积输入空间，输入集紧、点问题可行、松弛罚权严格为正。 |
| 数学结论 | 联合输入与松弛有且仅有一个最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_hasUniqueOptimum`](../ILeanSafeAutonomyCBF/Synthesis/OCBFGeometry.lean#L147) |
| 适用限制 | 不推出最优反馈的局部 Lipschitz 性。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.3 节 · 联合积分与最优性迁移

<a id="foc-149"></a>

### FOC-149 · 联合积分代价非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative joint cost |
| 来源 | [第 8.2.2.3 节 · 联合积分与最优性迁移（项目补充定理）](Chapter8Coverage.md#cost8223) |
| 数学假设 | 参考终时晚于初时，松弛罚权非负。 |
| 数学结论 | 联合代价非负。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.jointCost_nonneg`](../ILeanSafeAutonomyCBF/Synthesis/OCBFContinuous.lean#L42) |
| 适用限制 | 作优化比较时另需平方信号可积。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-150"></a>

### FOC-150 · 可执行参考的零代价最优性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero cost for an executable reference |
| 来源 | [第 8.2.2.3 节 · 联合积分与最优性迁移（项目补充定理）](Chapter8Coverage.md#cost8223) |
| 数学假设 | 实际执行留在定义域并逐时等于输入参考，零松弛满足所有行。 |
| 数学结论 | 该过程为联合积分问题全局最优解，代价为零。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.jointOptimal_exact`](../ILeanSafeAutonomyCBF/Synthesis/OCBFContinuous.lean#L48) |
| 适用限制 | 不保证轨迹唯一或首个输入可一直保持。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-151"></a>

### FOC-151 · 连续联合执行推出物理可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Physical feasibility of a joint execution |
| 来源 | [第 8.2.2.3 节 · 联合积分与最优性迁移（项目补充定理）](Chapter8Coverage.md#cost8223) |
| 数学假设 | 连续问题可行，初始层、递推正则性与比较条件成立，低层投影合格，实际扰动有界。 |
| 数学结论 | 实际执行满足物理输入、状态上下界和安全条件。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.Joint.physical`](../ILeanSafeAutonomyCBF/Synthesis/OCBFContinuous.lean#L65) |
| 适用限制 | 不负责给出解或证明跟踪收敛。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-152"></a>

### FOC-152 · 输入跟踪与松弛积分分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Decomposition of the joint cost |
| 来源 | [第 8.2.2.3 节 · 联合积分与最优性迁移（项目补充定理）](Chapter8Coverage.md#cost8223) |
| 数学假设 | 联合执行有效，输入偏差和松弛的平方分别可积。 |
| 数学结论 | 联合代价等于物理跟踪代价加权重乘松弛平方积分。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidJoint.cost_split`](../ILeanSafeAutonomyCBF/Synthesis/OCBFContinuous.lean#L72) |
| 适用限制 | 比较同一过程及同一终时。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-153"></a>

### FOC-153 · 联合积分最优的代价差判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Cost difference criterion for joint optimality |
| 来源 | [第 8.2.2.3 节 · 联合积分与最优性迁移（项目补充定理）](Chapter8Coverage.md#cost8223) |
| 数学假设 | 当前过程和松弛是有效候选。 |
| 数学结论 | 联合最优当且仅当对所有有效竞争者，松弛费用的超额不大于跟踪代价的节省。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidJoint.optimal_iff`](../ILeanSafeAutonomyCBF/Synthesis/OCBFContinuous.lean#L80) |
| 适用限制 | 竞争者取自身状态和参考。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-154"></a>

### FOC-154 · 零松弛下物理最优性迁移

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of a physical optimum at zero slack |
| 来源 | [第 8.2.2.3 节 · 联合积分与最优性迁移（项目补充定理）](Chapter8Coverage.md#cost8223) |
| 数学假设 | 物理最优解以零松弛满足联合约束，每个有效联合竞争者均物理可行。 |
| 数学结论 | 该解也是联合积分问题的全局最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.PhysicalOptimum.joint_of_zero`](../ILeanSafeAutonomyCBF/Synthesis/OCBFContinuous.lean#L91) |
| 适用限制 | 不要求两可行域相同，零松弛为充分条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-155"></a>

### FOC-155 · 沿候选状态比较推出积分最优

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Pointwise comparison on the candidate state graph |
| 来源 | [第 8.2.2.3 节 · 联合积分与最优性迁移（项目补充定理）](Chapter8Coverage.md#cost8223) |
| 数学假设 | 有效候选沿程逐点最优，每个竞争决策在候选状态处都有代价不增的可行替代。 |
| 数学结论 | 候选为联合积分全局最优解。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidJoint.optimal_of_pointwise`](../ILeanSafeAutonomyCBF/Synthesis/OCBFContinuous.lean#L108) |
| 适用限制 | 可行替代只用于逐点比较，不能省略跨状态条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.2.3 节 · 采样保持与递归可行性

<a id="foc-156"></a>

### FOC-156 · 保持时长与损失率的边界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hold duration and zero loss rate |
| 来源 | [第 8.2.2.3 节 · 采样保持与递归可行性（项目补充定理）](Chapter8Coverage.md#hold8223) |
| 数学假设 | 单行损失率非负。 |
| 数学结论 | 裕量条件等价于零损失率且初始非负，或正损失率且时长不超过裕量除以损失率。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_hold_margin_iff`](../ILeanSafeAutonomyCBF/Synthesis/OCBFHold.lean#L27) |
| 适用限制 | 这是给定损失界的判据，不声称物理安全的必要性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-157"></a>

### FOC-157 · 半开保持段延伸到终点

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Closing a half-open hold estimate |
| 来源 | [第 8.2.2.3 节 · 采样保持与递归可行性（项目补充定理）](Chapter8Coverage.md#hold8223) |
| 数学假设 | 正长度区间上有非负损失率、足够初始裕量、半开段损失估计及旧输入行的左连续性。 |
| 数学结论 | 同一裕量证书覆盖闭段。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_hold_of_Ico`](../ILeanSafeAutonomyCBF/Synthesis/OCBFHold.lean#L35) |
| 适用限制 | 终点评估使用旧输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-158"></a>

### FOC-158 · 保持输入满足整段硬约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Hard feasibility during a hold |
| 来源 | [第 8.2.2.3 节 · 采样保持与递归可行性（项目补充定理）](Chapter8Coverage.md#hold8223) |
| 数学假设 | 采样对可行，实际轨迹上每条收紧硬行有保持裕量证书。 |
| 数学结论 | 旧输入在整个闭段满足输入盒与所有硬行。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_hard_on_hold`](../ILeanSafeAutonomyCBF/Synthesis/OCBFHold.lean#L59) |
| 适用限制 | 旧松弛可以失效。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-159"></a>

### FOC-159 · 终点重选松弛的后继见证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasible restart with refreshed slack |
| 来源 | [第 8.2.2.3 节 · 采样保持与递归可行性（项目补充定理）](Chapter8Coverage.md#hold8223) |
| 数学假设 | 区间有序，采样决策可行且各硬行裕量覆盖闭段。 |
| 数学结论 | 旧输入搭配终点残差正部构成后继可行决策。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ocbf_restart`](../ILeanSafeAutonomyCBF/Synthesis/OCBFHold.lean#L68) |
| 适用限制 | 不要求旧输入在后继最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-160"></a>

### FOC-160 · 有限步递归可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite recursive feasibility |
| 来源 | [第 8.2.2.3 节 · 采样保持与递归可行性（项目补充定理）](Chapter8Coverage.md#hold8223) |
| 数学假设 | 给定分段执行、可行时选取最优对的求解规则和所选最优对的逐段裕量，初始点可行。 |
| 数学结论 | 全部采样点直至末次重启均可行。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.OCBFRun.recursive`](../ILeanSafeAutonomyCBF/Synthesis/OCBFHold.lean#L100) |
| 适用限制 | 不假设后继已可行，不证明执行存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-161"></a>

### FOC-161 · 采样最优与半开段施加

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Optimal samples and applied inputs |
| 来源 | [第 8.2.2.3 节 · 采样保持与递归可行性（项目补充定理）](Chapter8Coverage.md#hold8223) |
| 数学假设 | 有合格的有限步执行与初始可行性，当前索引严格小于步数。 |
| 数学结论 | 采样对最优，半开段内实际输入等于对应保持命令且硬约束成立。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.OCBFRun.active`](../ILeanSafeAutonomyCBF/Synthesis/OCBFHold.lean#L110) |
| 适用限制 | 不声称段内仍逐时最优。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-162"></a>

### FOC-162 · 多段受扰执行的闭时域安全

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Intersample safety of disturbed runs |
| 来源 | [第 8.2.2.3 节 · 采样保持与递归可行性（项目补充定理）](Chapter8Coverage.md#hold8223) |
| 数学假设 | 有限步执行与初始可行性，递推链初值、正则性、比较条件、低层实际投影及扰动预算成立。 |
| 数学结论 | 整个闭时域包括切换点与终点满足全部安全函数和状态上下界。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.OCBFRun.safe`](../ILeanSafeAutonomyCBF/Synthesis/OCBFHold.lean#L126) |
| 适用限制 | 已给定分段单侧解，不保证任意采样周期适用。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.1 节 · 两类扰动裕量

<a id="foc-163"></a>

### FOC-163 · 标称增长率的 Lie 分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Lie decomposition of nominal growth |
| 来源 | [第 8.2.3.1 节 · 两类扰动裕量（项目补充定理）](Chapter8Coverage.md#robust8231) |
| 数学假设 | 给定控制仿射系统、标量函数、状态和输入。 |
| 数学结论 | 标称增长率等于漂移与控制两项 Lie 导数之和。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.nominal_eq`](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L39) |
| 适用限制 | 代数恒等式，沿解求导另需可微。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-164"></a>

### FOC-164 · 受扰安全值的实际导数

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative along a disturbed solution |
| 来源 | [第 8.2.3.1 节 · 两类扰动裕量（项目补充定理）](Chapter8Coverage.md#robust8231) |
| 数学假设 | 给定闭区间受扰反馈解，安全函数沿解各点可微。 |
| 数学结论 | 安全值的区间内导数为标称增长率加扰动投影。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.actual_deriv`](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L46) |
| 适用限制 | 端点采用区间内单侧导数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-165"></a>

### FOC-165 · 鲁棒行保持非负

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety from a robust row |
| 来源 | [第 8.2.3.1 节 · 两类扰动裕量（项目补充定理）](Chapter8Coverage.md#robust8231) |
| 数学假设 | 给定受扰解、沿程可微、初值非负、增益在负半轴非正，实际扰动在集合内且沿程鲁棒行成立。 |
| 数学结论 | 闭区间内安全值始终非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.safe_on`](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L55) |
| 适用限制 | 只适用于已有解，未从负初值推出恢复。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-166"></a>

### FOC-166 · 范数球内导数下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative floor on a norm ball |
| 来源 | [第 8.2.3.1 节 · 两类扰动裕量（项目补充定理）](Chapter8Coverage.md#robust8231) |
| 数学假设 | 给定状态、同一输入、目标下界和非负半径。 |
| 数学结论 | 对球内所有扰动成立当且仅当标称增长覆盖下界与算子范数裕量之和。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.robustLower_ball_iff`](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L66) |
| 适用限制 | 不要求存在使范数取到的方向。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-167"></a>

### FOC-167 · 式 (8.35) 的精确含义

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact norm robust CBF row |
| 来源 | [第 8.2.3.1 节 · 两类扰动裕量（项目补充定理）](Chapter8Coverage.md#robust8231) |
| 数学假设 | 扰动半径非负，给定增益与输入。 |
| 数学结论 | 扣除范数裕量的行等价于所有球内扰动下的实际 CBF 行。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.norm_cbf_iff`](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L75) |
| 适用限制 | 给定单个实际扰动时该裕量可能保守。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-168"></a>

### FOC-168 · 分量盒的坐标表达

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Coordinate description of a component box |
| 来源 | [第 8.2.3.1 节 · 两类扰动裕量（项目补充定理）](Chapter8Coverage.md#robust8231) |
| 数学假设 | 有限可判等指标集，选择各坐标单位向量。 |
| 数学结论 | 属于方向盒当且仅当逐坐标绝对值不超过对应半宽。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.mem_componentBox_iff`](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L97) |
| 适用限制 | 不要求欧氏范数。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-169"></a>

### FOC-169 · 扰动盒的最小有符号投影

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Least signed box projection |
| 来源 | [第 8.2.3.1 节 · 两类扰动裕量（项目补充定理）](Chapter8Coverage.md#robust8231) |
| 数学假设 | 有限方向、各半宽非负、连续线性泛函。 |
| 数学结论 | 投影最小值是各方向绝对投影乘半宽之和的相反数，由角点达到。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.component_min`](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L107) |
| 适用限制 | 允许零宽及重复方向。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-170"></a>

### FOC-170 · 扰动盒内导数下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Derivative floor on a component box |
| 来源 | [第 8.2.3.1 节 · 两类扰动裕量（项目补充定理）](Chapter8Coverage.md#robust8231) |
| 数学假设 | 有限独立系数盒、半宽非负、固定输入。 |
| 数学结论 | 所有盒内扰动下的导数下界等价于标称增长覆盖目标与分量裕量。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.robustLower_box_iff`](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L131) |
| 适用限制 | 有耦合限制的子集可有更小的最坏损失。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-171"></a>

### FOC-171 · 式 (8.36) 的精确含义

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact componentwise robust CBF row |
| 来源 | [第 8.2.3.1 节 · 两类扰动裕量（项目补充定理）](Chapter8Coverage.md#robust8231) |
| 数学假设 | 给定增益、输入、有限方向与非负半宽。 |
| 数学结论 | 扣除分量裕量的行等价于对整个扰动盒的鲁棒 CBF 行。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.component_cbf_iff`](../ILeanSafeAutonomyCBF/Recovery/Robust.lean#L145) |
| 适用限制 | 方向取坐标基才是通常的逐坐标写法。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.1 节 · 首次到达与恢复期限

<a id="foc-172"></a>

### FOC-172 · 实际导数积分与安全值变化

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integral balance of the safety output |
| 来源 | [第 8.2.3.1 节 · 首次到达与恢复期限（项目补充定理）](Chapter8Coverage.md#deadline8231) |
| 数学假设 | 闭区间内有给定导数，导数区间可积，终点在区间内。 |
| 数学结论 | 起点到该时刻的导数积分等于安全值增量。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Evolves.balance`](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L46) |
| 适用限制 | 无需增长率非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-173"></a>

### FOC-173 · 到达闭安全集的累计判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact budget for reaching the closed safe set |
| 来源 | [第 8.2.3.1 节 · 首次到达与恢复期限（项目补充定理）](Chapter8Coverage.md#deadline8231) |
| 数学假设 | 给定区间导数，实际导数非负且可积，期限在解区间内。 |
| 数学结论 | 截至期限曾经非负当且仅当导数积分不小于初始缺口。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Evolves.recovered_iff`](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L60) |
| 适用限制 | 变号时先到达再退出可能破坏必要性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-174"></a>

### FOC-174 · 进入安全集内部的累计判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact budget for strict positivity |
| 来源 | [第 8.2.3.1 节 · 首次到达与恢复期限（项目补充定理）](Chapter8Coverage.md#deadline8231) |
| 数学假设 | 给定区间导数，实际导数非负且可积，期限在解区间内。 |
| 数学结论 | 截至期限曾经严格为正当且仅当实际积分严格大于初始缺口。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Evolves.positive_iff`](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L71) |
| 适用限制 | 等号仅保证触及边界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-175"></a>

### FOC-175 · 沿程可积下界估计

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integrated lower estimate |
| 来源 | [第 8.2.3.1 节 · 首次到达与恢复期限（项目补充定理）](Chapter8Coverage.md#deadline8231) |
| 数学假设 | 安全值具有可积导数，另有逐点可积下界，考察区间内时刻。 |
| 数学结论 | 安全值至少为初值加下界的累计积分。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Evolves.lower`](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L83) |
| 适用限制 | 允许增长率变号。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-176"></a>

### FOC-176 · 越界区的累计恢复保证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First hit from a cumulative lower bound |
| 来源 | [第 8.2.3.1 节 · 首次到达与恢复期限（项目补充定理）](Chapter8Coverage.md#deadline8231) |
| 数学假设 | 负初值，实际导数与下界可积，仅负值处要求导数支配下界，期限内累计下界覆盖缺口。 |
| 数学结论 | 存在不晚于期限的首个零点，此前严格为负。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Evolves.hit_of_budget`](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L111) |
| 适用限制 | 未限制到达后的运动。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-177"></a>

### FOC-177 · 区间内线性增长界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Linear growth on subintervals |
| 来源 | [第 8.2.3.1 节 · 首次到达与恢复期限（项目补充定理）](Chapter8Coverage.md#deadline8231) |
| 数学假设 | 区间内有导数，逐点有常数下界，所取两时刻有序。 |
| 数学结论 | 安全增量至少为该下界乘时间差。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Evolves.growth`](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L126) |
| 适用限制 | 无需导数可积或连续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-178"></a>

### FOC-178 · 首次恢复时间上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First recovery deadline |
| 来源 | [第 8.2.3.1 节 · 首次到达与恢复期限（项目补充定理）](Chapter8Coverage.md#deadline8231) |
| 数学假设 | 负初值，区间内有导数，越界处实际导数至少为正数 ε，解覆盖计算期限。 |
| 数学结论 | 至迟在起始时刻加初始缺口除以 ε 首次到零。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Evolves.hit_of_rate`](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L138) |
| 适用限制 | 不推出继续留在安全集内。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-179"></a>

### FOC-179 · 持续净增长下的严格穿越

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict crossing under sustained growth |
| 来源 | [第 8.2.3.1 节 · 首次到达与恢复期限（项目补充定理）](Chapter8Coverage.md#deadline8231) |
| 数学假设 | 负初值，解覆盖恢复期限，正的统一导数下界贯穿整个区间。 |
| 数学结论 | 期限内首次到零，随后至本段终点均严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Evolves.crossing`](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L156) |
| 适用限制 | 首个零点若在段末，则段内没有后续时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-180"></a>

### FOC-180 · 单侧导数下的安全切换

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safe switch with one-sided derivatives |
| 来源 | [第 8.2.3.1 节 · 首次到达与恢复期限（项目补充定理）](Chapter8Coverage.md#deadline8231) |
| 数学假设 | 负初值、恢复段持续统一正增长并覆盖期限，后段有区间导数、接续值相同且负值处导数非负。 |
| 数学结论 | 切换起整个后段安全值非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Evolves.switch_safe`](../ILeanSafeAutonomyCBF/Recovery/Deadline.lean#L169) |
| 适用限制 | 允许两侧导数不同，也允许停在边界。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.1 节 · 标称恢复行与共同输入

<a id="foc-181"></a>

### FOC-181 · 规范恢复决策的可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of the canonical decision |
| 来源 | [第 8.2.3.1 节 · 标称恢复行与共同输入（项目补充定理）](Chapter8Coverage.md#program8231) |
| 数学假设 | 固定恢复问题与输入，取最佳松弛及该输入的标称增长率。 |
| 数学结论 | 规范决策可行当且仅当输入满足保留硬行且增长率为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Program.canonical_iff`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryQP.lean#L46) |
| 适用限制 | 软行允许自由松弛。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-182"></a>

### FOC-182 · 严格恢复问题非空判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict recovery feasibility |
| 来源 | [第 8.2.3.1 节 · 标称恢复行与共同输入（项目补充定理）](Chapter8Coverage.md#program8231) |
| 数学假设 | 给定恢复问题。 |
| 数学结论 | 存在可行三元决策当且仅当保留硬集内存在正增长输入。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Program.feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryQP.lean#L49) |
| 适用限制 | 不含最优解存在性。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-183"></a>

### FOC-183 · 式 (8.37) 的联合约束

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recovery feasibility with retained rows |
| 来源 | [第 8.2.3.1 节 · 标称恢复行与共同输入（项目补充定理）](Chapter8Coverage.md#program8231) |
| 数学假设 | 固定时刻、状态、替换行及决策。 |
| 数学结论 | 可行性等价于输入合法、其余硬行、软行及严格正的标称增长下界同时成立。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.recovery_feasible_iff`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryQP.lean#L71) |
| 适用限制 | 只替换一行，未自动抵消扰动。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.1 节 · 增长奖励与最优解存在性

<a id="foc-184"></a>

### FOC-184 · 正下限修正的可行性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Feasibility of a positive floor |
| 来源 | [第 8.2.3.1 节 · 增长奖励与最优解存在性（项目补充定理）](Chapter8Coverage.md#optimum8231) |
| 数学假设 | 给定严格正下限 ε。 |
| 数学结论 | 修正问题可行当且仅当有硬可行输入使标称增长至少为 ε。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Program.guarded_iff`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L30) |
| 适用限制 | 修正可能排除严格正但过小的速率。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-185"></a>

### FOC-185 · 约化目标下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reduced objective bound |
| 来源 | [第 8.2.3.1 节 · 增长奖励与最优解存在性（项目补充定理）](Chapter8Coverage.md#optimum8231) |
| 数学假设 | 奖励系数非负，给定可行决策。 |
| 数学结论 | 同输入的约化目标不超过原决策代价。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Program.reduced_le`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L38) |
| 适用限制 | 仅比较同输入的松弛和增长变量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-186"></a>

### FOC-186 · 约化恢复最优性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Reduced optimality of the canonical decision |
| 来源 | [第 8.2.3.1 节 · 增长奖励与最优解存在性（项目补充定理）](Chapter8Coverage.md#optimum8231) |
| 数学假设 | 增长奖励非负，给定候选输入。 |
| 数学结论 | 规范决策最优当且仅当输入在正增长硬集上达到约化目标最小值。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Program.canonical_optimal_iff`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L42) |
| 适用限制 | 未断言最小值必然存在。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-187"></a>

### FOC-187 · 最优决策用满所选输入的增长率

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Rate saturation at the chosen input |
| 来源 | [第 8.2.3.1 节 · 增长奖励与最优解存在性（项目补充定理）](Chapter8Coverage.md#optimum8231) |
| 数学假设 | 存在最优决策且增长奖励严格为正。 |
| 数学结论 | 最优增长变量等于所选输入的标称增长率。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Program.IsOptimal.saturates`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L53) |
| 适用限制 | 不同输入之间仍有代价权衡。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-188"></a>

### FOC-188 · 最优增长奖励的差额判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Exact reward gap test |
| 来源 | [第 8.2.3.1 节 · 增长奖励与最优解存在性（项目补充定理）](Chapter8Coverage.md#optimum8231) |
| 数学假设 | 非负增长奖励，候选输入硬可行且有正增长。 |
| 数学结论 | 规范决策最优当且仅当任何替代输入的奖励增量均不超过其约化基础代价增量。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Program.reward_gap_iff`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L61) |
| 适用限制 | 比较严格正增长域中的所有输入。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-189"></a>

### FOC-189 · 一般正下限问题的取到性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment under a positive floor |
| 来源 | [第 8.2.3.1 节 · 增长奖励与最优解存在性（项目补充定理）](Chapter8Coverage.md#optimum8231) |
| 数学假设 | 正下限、非负奖励、硬集紧、增长率与约化代价连续，修正问题可行。 |
| 数学结论 | 存在修正问题的最优三元决策。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Program.guarded_attainment`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L69) |
| 适用限制 | 不保证去掉下限后仍取到。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-190"></a>

### FOC-190 · 有限多行共享正速率

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common positive rate for finitely many rows |
| 来源 | [第 8.2.3.1 节 · 增长奖励与最优解存在性（项目补充定理）](Chapter8Coverage.md#optimum8231) |
| 数学假设 | 有限非空行族、同一基础问题。 |
| 数学结论 | 存在共同正速率和可行决策当且仅当同一硬可行输入使每一行增长为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Program.common_rate_iff`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L83) |
| 适用限制 | 逐行各自可行不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-191"></a>

### FOC-191 · 可达到的最大标称增长率

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attained maximal nominal rate |
| 来源 | [第 8.2.3.1 节 · 增长奖励与最优解存在性（项目补充定理）](Chapter8Coverage.md#optimum8231) |
| 数学假设 | 输入集紧，单点严格恢复问题可行。 |
| 数学结论 | 有一项可行决策的增长变量不小于任何其他可行决策。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.recovery_max_rate`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L122) |
| 适用限制 | 未要求该决策使带奖励目标最小。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-192"></a>

### FOC-192 · 带正下限的恢复控制器有解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Attainment for the guarded controller |
| 来源 | [第 8.2.3.1 节 · 增长奖励与最优解存在性（项目补充定理）](Chapter8Coverage.md#optimum8231) |
| 数学假设 | 紧输入集、正奖励、正下限且修正问题可行。 |
| 数学结论 | 存在满足该下限的最优恢复决策。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.recovery_guarded_optimum`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryOptimum.lean#L134) |
| 适用限制 | 逐点存在性不含反馈正则性。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.1 节 · 恢复段的积分目标

<a id="foc-193"></a>

### FOC-193 · 式 (8.38) 的积分分解

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integral form of the recovery objective |
| 来源 | [第 8.2.3.1 节 · 恢复段的积分目标（项目补充定理）](Chapter8Coverage.md#cost8231) |
| 数学假设 | 有合格的固定时域恢复执行，含状态域、逐时行、跟踪、松弛平方及两种标称量的可积性。 |
| 数学结论 | 联合代价减去累计增长奖励等于恢复单点代价的积分。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidRecovery.integral`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryCost.lean#L48) |
| 适用限制 | 时域从越界重启时刻算起。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-194"></a>

### FOC-194 · 累计标称速率上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Integral bound by nominal growth |
| 来源 | [第 8.2.3.1 节 · 恢复段的积分目标（项目补充定理）](Chapter8Coverage.md#cost8231) |
| 数学假设 | 给定合格恢复执行。 |
| 数学结论 | 增长变量的积分不超过沿执行的标称增长积分。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidRecovery.nominal_upper`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryCost.lean#L56) |
| 适用限制 | 实际增量还要加扰动投影。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-195"></a>

### FOC-195 · 恢复段全局最优性差额判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Global recovery cost gap criterion |
| 来源 | [第 8.2.3.1 节 · 恢复段的积分目标（项目补充定理）](Chapter8Coverage.md#cost8231) |
| 数学假设 | 固定时域及同一恢复问题，候选执行合格。 |
| 数学结论 | 全局最优等价于所有合格竞争轨迹的额外增长奖励均不超过联合基础代价增量。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidRecovery.optimal_iff_cost_gap`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryCost.lean#L62) |
| 适用限制 | 按各轨迹实际状态比较。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-196"></a>

### FOC-196 · 零基础代价与最大累计增长

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Optimality from maximal accumulated growth |
| 来源 | [第 8.2.3.1 节 · 恢复段的积分目标（项目补充定理）](Chapter8Coverage.md#cost8231) |
| 数学假设 | 合格执行、正奖励、联合基础代价为零，累计增长变量不小于任一合格竞争者。 |
| 数学结论 | 该执行使恢复积分代价全局最小。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidRecovery.optimal_of_max_growth`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryCost.lean#L75) |
| 适用限制 | 充分条件，不推出最短恢复时间。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.1 节 · 实际恢复与安全切换

<a id="foc-197"></a>

### FOC-197 · 受扰恢复执行的标量演化

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Scalar evolution of a recovery execution |
| 来源 | [第 8.2.3.1 节 · 实际恢复与安全切换（项目补充定理）](Chapter8Coverage.md#executed8231) |
| 数学假设 | 给定合格恢复执行及被替换的安全行。 |
| 数学结论 | 安全值的区间导数为实际增长率。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidRecovery.evolves`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryExecution.lean#L37) |
| 适用限制 | 实际导数包含扰动。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-198"></a>

### FOC-198 · 有符号投影下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Projected lower bound on actual growth |
| 来源 | [第 8.2.3.1 节 · 实际恢复与安全切换（项目补充定理）](Chapter8Coverage.md#executed8231) |
| 数学假设 | 合格恢复执行，时刻属于执行区间。 |
| 数学结论 | 实际增长至少为增长决策加实际扰动投影。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidRecovery.projected_lower`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryExecution.lean#L43) |
| 适用限制 | 投影可能为负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-199"></a>

### FOC-199 · 净增长预算与首次恢复

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Recovery from a net growth budget |
| 来源 | [第 8.2.3.1 节 · 实际恢复与安全切换（项目补充定理）](Chapter8Coverage.md#executed8231) |
| 数学假设 | 合格执行、负初值、扰动投影和净下界可积，负值处下界受增长变量加投影支配，累计覆盖缺口。 |
| 数学结论 | 给定期限内存在首个零点。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidRecovery.hit_of_integral`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryExecution.lean#L50) |
| 适用限制 | 无须统一正净速率。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-200"></a>

### FOC-200 · 净速率与首次恢复期限

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First hit from a net rate |
| 来源 | [第 8.2.3.1 节 · 实际恢复与安全切换（项目补充定理）](Chapter8Coverage.md#executed8231) |
| 数学假设 | 合格执行、负初值，越界期间增长变量加投影至少为 ε 正数，执行覆盖期限。 |
| 数学结论 | 初始缺口除以 ε 给出首次到达所需时长上界。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidRecovery.hit_of_net_rate`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryExecution.lean#L64) |
| 适用限制 | 标称正性不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-201"></a>

### FOC-201 · 范数扰动下的严格穿越

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust crossing under a norm budget |
| 来源 | [第 8.2.3.1 节 · 实际恢复与安全切换（项目补充定理）](Chapter8Coverage.md#executed8231) |
| 数学假设 | 合格执行、负初值、实际扰动受界，增长变量全段覆盖范数裕量及统一正下限，执行覆盖期限。 |
| 数学结论 | 期限内首次到零，之后在段内严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidRecovery.crossing_of_ball`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryExecution.lean#L73) |
| 适用限制 | 若段末首次到达，仅保证端点等于零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-202"></a>

### FOC-202 · 恢复后切换至鲁棒安全行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Robust safety after the recovery phase |
| 来源 | [第 8.2.3.1 节 · 实际恢复与安全切换（项目补充定理）](Chapter8Coverage.md#executed8231) |
| 数学假设 | 合格负初值恢复执行、全段统一正净增长并覆盖期限。后段受扰解从末状态出发，扰动在集合内，鲁棒行成立且负半轴增益非正。 |
| 数学结论 | 后段闭区间内该行安全值非负。 |
| Lean 声明 | [`SafeAutonomyCBF.FreeOCP.Tracking.ValidRecovery.safe_after`](../ILeanSafeAutonomyCBF/Synthesis/RecoveryExecution.lean#L90) |
| 适用限制 | 不保证后段解存在或自动严格为正。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.2 节 · 正阶与最小性

<a id="foc-203"></a>

### FOC-203 · 正阶的上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Upper bound on the positive degree |
| 来源 | [第 8.2.3.2 节 · 正阶与最小性（项目补充定理）](Chapter8Coverage.md#degree8232) |
| 数学假设 | 给定阶数 m、各阶值和时刻。 |
| 数学结论 | 正阶至多为 m。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.positiveDegree_le`](../ILeanSafeAutonomyCBF/Recovery/PositiveDegree.lean#L50) |
| 适用限制 | 取 m 仅表示较低阶没有严格正值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-204"></a>

### FOC-204 · 正导数给出正阶上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Upper bound from a positive entry |
| 来源 | [第 8.2.3.2 节 · 正阶与最小性（项目补充定理）](Chapter8Coverage.md#degree8232) |
| 数学假设 | 某个低于 m 的索引 i 处严格为正。 |
| 数学结论 | 正阶不超过 i。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.positiveDegree_le_of_pos`](../ILeanSafeAutonomyCBF/Recovery/PositiveDegree.lean#L54) |
| 适用限制 | 不要求 i 是最小索引。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-205"></a>

### FOC-205 · 正阶之前各项非正

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonpositivity below the positive degree |
| 来源 | [第 8.2.3.2 节 · 正阶与最小性（项目补充定理）](Chapter8Coverage.md#degree8232) |
| 数学假设 | 给定严格小于当前正阶的索引。 |
| 数学结论 | 该阶的值非正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.nonpos_before`](../ILeanSafeAutonomyCBF/Recovery/PositiveDegree.lean#L58) |
| 适用限制 | 零值也允许。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-206"></a>

### FOC-206 · 低于相对阶时的正阶判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Characterization below the relative degree |
| 来源 | [第 8.2.3.2 节 · 正阶与最小性（项目补充定理）](Chapter8Coverage.md#degree8232) |
| 数学假设 | 候选正阶 r 小于 m。 |
| 数学结论 | 正阶等于 r 当且仅当该阶严格为正且所有更低阶非正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.positiveDegree_eq_iff`](../ILeanSafeAutonomyCBF/Recovery/PositiveDegree.lean#L62) |
| 适用限制 | 只检查给定时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-207"></a>

### FOC-207 · 正阶等于相对阶的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Fallback degree criterion |
| 来源 | [第 8.2.3.2 节 · 正阶与最小性（项目补充定理）](Chapter8Coverage.md#degree8232) |
| 数学假设 | 给定 m、各阶值与时刻。 |
| 数学结论 | 正阶等于 m 当且仅当 0 至 m−1 阶全部非正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.positiveDegree_eq_top_iff`](../ILeanSafeAutonomyCBF/Recovery/PositiveDegree.lean#L71) |
| 适用限制 | 不要求第 m 阶严格为正。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-208"></a>

### FOC-208 · 正阶为零的判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Zero positive degree criterion |
| 来源 | [第 8.2.3.2 节 · 正阶与最小性（项目补充定理）](Chapter8Coverage.md#degree8232) |
| 数学假设 | 相对阶 m 严格为正。 |
| 数学结论 | 正阶为零当且仅当安全值严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.positiveDegree_zero_iff`](../ILeanSafeAutonomyCBF/Recovery/PositiveDegree.lean#L79) |
| 适用限制 | 触及零边界时正阶一定非零。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-209"></a>

### FOC-209 · 正阶严格下降的存在判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict rank comparison by a witness |
| 来源 | [第 8.2.3.2 节 · 正阶与最小性（项目补充定理）](Chapter8Coverage.md#degree8232) |
| 数学假设 | 比较阈值 r 不超过 m。 |
| 数学结论 | 当前正阶小于 r 当且仅当存在低于 r 的严格正值。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.positiveDegree_lt_iff`](../ILeanSafeAutonomyCBF/Recovery/PositiveDegree.lean#L83) |
| 适用限制 | 不要求恰好下降一级。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-210"></a>

### FOC-210 · 关键行严格正的精确门槛

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict threshold for the critical row |
| 来源 | [第 8.2.3.2 节 · 正阶与最小性（项目补充定理）](Chapter8Coverage.md#degree8232) |
| 数学假设 | 正阶为 r，以第 r 阶实际值作为关键行斜率。 |
| 数学结论 | 该行严格为正当且仅当实际值严格超过 ε。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.live_critical_iff`](../ILeanSafeAutonomyCBF/Recovery/PositiveDegree.lean#L92) |
| 适用限制 | 这是代数判据，认定斜率另需导数相容性。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.2 节 · 逐时与分段递推

<a id="foc-211"></a>

### FOC-211 · 式 (8.40) 的逐时行

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Instantaneous recursion row |
| 来源 | [第 8.2.3.2 节 · 逐时与分段递推（项目补充定理）](Chapter8Coverage.md#rows8232) |
| 数学假设 | 整段逐时递推成立，行号在范围内且时刻属于该段。 |
| 数学结论 | 该行等于按这一时刻的正阶选取的分支。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.LiveRecursion.at_row`](../ILeanSafeAutonomyCBF/Recovery/Recursion.lean#L39) |
| 适用限制 | 逐时递推本身要求各低层在段内可导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-212"></a>

### FOC-212 · 常正阶段与固定递推的相容性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Freezing a constant instantaneous degree |
| 来源 | [第 8.2.3.2 节 · 逐时与分段递推（项目补充定理）](Chapter8Coverage.md#rows8232) |
| 数学假设 | 有逐时递推且区间内正阶恒为 r。 |
| 数学结论 | 得到相同层函数的固定正阶递推。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.LiveRecursion.freeze`](../ILeanSafeAutonomyCBF/Recovery/Recursion.lean#L44) |
| 适用限制 | 跨正阶跳变点不能直接套用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-213"></a>

### FOC-213 · 固定关键层以下的导数一致性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Raw derivatives below a frozen rank |
| 来源 | [第 8.2.3.2 节 · 逐时与分段递推（项目补充定理）](Chapter8Coverage.md#rows8232) |
| 数学假设 | 固定递推、实际导数链、正长度闭区间，层号小于固定指标 r 且 r 不超过 m。 |
| 数学结论 | 该层在全段等于同阶实际导数。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.RecursionOn.jet_eq_of_lt`](../ILeanSafeAutonomyCBF/Recovery/Recursion.lean#L65) |
| 适用限制 | 依赖导数唯一性，包括单侧端点。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-214"></a>

### FOC-214 · 固定关键层的精确值

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Value at the frozen critical row |
| 来源 | [第 8.2.3.2 节 · 逐时与分段递推（项目补充定理）](Chapter8Coverage.md#rows8232) |
| 数学假设 | 固定递推、实际导数链、正长度闭区间且 1≤r≤m。 |
| 数学结论 | 关键层等于第 r 阶实际导数减 ε。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.RecursionOn.critical`](../ILeanSafeAutonomyCBF/Recovery/Recursion.lean#L76) |
| 适用限制 | 当 r=m 时涉及输入决定的最高阶值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-215"></a>

### FOC-215 · 重启时关键层的非负条件

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Nonnegative initialization at restart |
| 来源 | [第 8.2.3.2 节 · 逐时与分段递推（项目补充定理）](Chapter8Coverage.md#rows8232) |
| 数学假设 | 固定递推、实际导数链、区间长度为正且 1≤r≤m。 |
| 数学结论 | 起点关键层非负当且仅当第 r 阶起始值至少为 ε。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.RecursionOn.restart_iff`](../ILeanSafeAutonomyCBF/Recovery/Recursion.lean#L86) |
| 适用限制 | 还应另验其他上层初值。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-216"></a>

### FOC-216 · 上部递推链的非负保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Preservation of the initialized upper chain |
| 来源 | [第 8.2.3.2 节 · 逐时与分段递推（项目补充定理）](Chapter8Coverage.md#rows8232) |
| 数学假设 | 固定递推，从 r 到 m−1 层初值非负，负值处增益非正，末层全程非负。 |
| 数学结论 | 从 r 至 m 的每一层在给定区间内非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.RecursionOn.tail_nonneg`](../ILeanSafeAutonomyCBF/Recovery/Recursion.lean#L92) |
| 适用限制 | 更低各层可能仍然越界。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.2 节 · 输入能力与受扰导数

<a id="foc-217"></a>

### FOC-217 · 最高层范数球下界与行裕量

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Top derivative floor and robust row slack |
| 来源 | [第 8.2.3.2 节 · 输入能力与受扰导数（项目补充定理）](Chapter8Coverage.md#authority8232) |
| 数学假设 | 指定末次漂移迭代、状态、输入，扰动球半径非负。 |
| 数学结论 | 对球内所有扰动达到指定下界当且仅当该行净裕量达到该下界。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.robust_top_iff`](../ILeanSafeAutonomyCBF/Recovery/Authority.lean#L40) |
| 适用限制 | 代数判据，解释为实际最高阶导数还需低层相容。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-218"></a>

### FOC-218 · 固定输入的最高层正速率判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive robust top rate at a fixed input |
| 来源 | [第 8.2.3.2 节 · 输入能力与受扰导数（项目补充定理）](Chapter8Coverage.md#authority8232) |
| 数学假设 | 范数半径非负，选定输入。 |
| 数学结论 | 存在对整个球有效的正速率下界当且仅当该输入的净裕量严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.positive_top_iff`](../ILeanSafeAutonomyCBF/Recovery/Authority.lean#L48) |
| 适用限制 | 零裕量不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-219"></a>

### FOC-219 · 紧输入集上的正裕量判据

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Positive maximal slack on a compact input set |
| 来源 | [第 8.2.3.2 节 · 输入能力与受扰导数（项目补充定理）](Chapter8Coverage.md#authority8232) |
| 数学假设 | 备选输入集非空且紧，扰动半径非负。 |
| 数学结论 | 存在共同应对所有球内扰动的输入和正下界当且仅当最大行裕量严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.positive_margin_iff`](../ILeanSafeAutonomyCBF/Recovery/Authority.lean#L56) |
| 适用限制 | 输入集应包含当前所有保留约束，结论为单点判据。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-220"></a>

### FOC-220 · 多条最高阶约束的共同正下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Common robust floor for finitely many highest rows |
| 来源 | [第 8.2.3.2 节 · 输入能力与受扰导数（项目补充定理）](Chapter8Coverage.md#authority8232) |
| 数学假设 | 有限非空约束族，同一系统及状态，球半径非负。 |
| 数学结论 | 存在合法输入和共同正下界当且仅当同一合法输入使每条净裕量为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.common_top_iff`](../ILeanSafeAutonomyCBF/Recovery/Authority.lean#L69) |
| 适用限制 | 各条可使用不同阶数，单独可行不足。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-221"></a>

### FOC-221 · 低层扰动消去时的实际导数链

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Executed jet under lower projection cancellation |
| 来源 | [第 8.2.3.2 节 · 输入能力与受扰导数（项目补充定理）](Chapter8Coverage.md#authority8232) |
| 数学假设 | 相对阶证书、给定受扰解、全段留在证书域，所有低层扰动投影为零。 |
| 数学结论 | 低阶漂移迭代和最高层实际导数组成区间导数链。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.jetOn_of_zero_lower`](../ILeanSafeAutonomyCBF/Recovery/Authority.lean#L94) |
| 适用限制 | 低层投影消去是充分条件。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-222"></a>

### FOC-222 · 沿所选输入传递最高层速率界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Transfer of the top floor along an input |
| 来源 | [第 8.2.3.2 节 · 输入能力与受扰导数（项目补充定理）](Chapter8Coverage.md#authority8232) |
| 数学假设 | 每时刻实际扰动在指定球内，所选输入的最高层净裕量全段不低于同一常数。 |
| 数学结论 | 构造的序列在第 m 项满足相同下界。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.jet_top_lower`](../ILeanSafeAutonomyCBF/Recovery/Authority.lean#L115) |
| 适用限制 | 解释为物理导数还需实际导数链。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.2 节 · 单阶段定量恢复

<a id="foc-223"></a>

### FOC-223 · 恢复阶段给出固定递推

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Fixed recursion of a certified phase |
| 来源 | [第 8.2.3.2 节 · 单阶段定量恢复（项目补充定理）](Chapter8Coverage.md#phase8232) |
| 数学假设 | 有单阶段执行证书。 |
| 数学结论 | 其层函数与斜率满足阶段内固定指标的式 (8.40)。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Phase.recursion`](../ILeanSafeAutonomyCBF/Recovery/Phase.lean#L67) |
| 适用限制 | 正阶仅在重启时重新测量。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-224"></a>

### FOC-224 · 恢复阶段的上部链保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Upper layers along a recovery phase |
| 来源 | [第 8.2.3.2 节 · 单阶段定量恢复（项目补充定理）](Chapter8Coverage.md#phase8232) |
| 数学假设 | 给定阶段证书，时刻在本段内，索引介于 r 与 m 之间。 |
| 数学结论 | 对应辅助层非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Phase.preserves`](../ILeanSafeAutonomyCBF/Recovery/Phase.lean#L71) |
| 适用限制 | 不要求原始安全值非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-225"></a>

### FOC-225 · 关键导数的净增长下界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Net growth from the certified upper chain |
| 来源 | [第 8.2.3.2 节 · 单阶段定量恢复（项目补充定理）](Chapter8Coverage.md#phase8232) |
| 数学假设 | 给定正时长恢复阶段及段内时刻。 |
| 数学结论 | 实际第 r 阶导数至少为该段的正速率 ε。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Phase.net`](../ILeanSafeAutonomyCBF/Recovery/Phase.lean#L78) |
| 适用限制 | 末层约束与各个必要初值均由证书提供。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-226"></a>

### FOC-226 · 前一层的实际演化

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Evolution of the preceding derivative |
| 来源 | [第 8.2.3.2 节 · 单阶段定量恢复（项目补充定理）](Chapter8Coverage.md#phase8232) |
| 数学假设 | 给定单阶段执行证书。 |
| 数学结论 | 第 r−1 阶的实际导数为第 r 阶值。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Phase.previous`](../ILeanSafeAutonomyCBF/Recovery/Phase.lean#L82) |
| 适用限制 | 只在该阶段上求导。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-227"></a>

### FOC-227 · 恢复阶段的线性增长估计

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Linear growth of the preceding derivative |
| 来源 | [第 8.2.3.2 节 · 单阶段定量恢复（项目补充定理）](Chapter8Coverage.md#phase8232) |
| 数学假设 | 给定正时长阶段和区间内时刻。 |
| 数学结论 | 第 r−1 阶的增量至少等于 ε 乘已经过的时间。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Phase.estimate`](../ILeanSafeAutonomyCBF/Recovery/Phase.lean#L87) |
| 适用限制 | 不要求导数额外可积。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-228"></a>

### FOC-228 · 给定目标值的到达保证

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Deadline for a prescribed target |
| 来源 | [第 8.2.3.2 节 · 单阶段定量恢复（项目补充定理）](Chapter8Coverage.md#phase8232) |
| 数学假设 | 正时长恢复阶段，时长至少为目标与第 r−1 阶初值之差除以 ε。 |
| 数学结论 | 该阶终值不低于目标。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Phase.target`](../ILeanSafeAutonomyCBF/Recovery/Phase.lean#L91) |
| 适用限制 | 目标若取零，仅保证非负。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-229"></a>

### FOC-229 · 前一层首次到零与穿越

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First hit and crossing of the preceding derivative |
| 来源 | [第 8.2.3.2 节 · 单阶段定量恢复（项目补充定理）](Chapter8Coverage.md#phase8232) |
| 数学假设 | 第 r−1 阶初值为负，阶段覆盖初始缺口除以 ε 的时长。 |
| 数学结论 | 该阶在期限内首次到零，之前为负，随后在该段内严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Phase.hit`](../ILeanSafeAutonomyCBF/Recovery/Phase.lean#L97) |
| 适用限制 | 最后时刻触零时没有后续段内时刻。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-230"></a>

### FOC-230 · 严格超过零点期限时正阶下降

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict degree drop beyond the zero deadline |
| 来源 | [第 8.2.3.2 节 · 单阶段定量恢复（项目补充定理）](Chapter8Coverage.md#phase8232) |
| 数学假设 | 阶段时长为正且严格超过第 r−1 阶的零点期限。 |
| 数学结论 | 终点正阶严格小于固定指标 r。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Phase.drop`](../ILeanSafeAutonomyCBF/Recovery/Phase.lean#L104) |
| 适用限制 | 不要求只下降一级。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-231"></a>

### FOC-231 · 正目标同时保证增长和降阶

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Progress at a positive target deadline |
| 来源 | [第 8.2.3.2 节 · 单阶段定量恢复（项目补充定理）](Chapter8Coverage.md#phase8232) |
| 数学假设 | 给定固定阶 r 的阶段证书，起始正阶为 r，目标 θ 严格为正，阶段时长至少为目标缺口除以 ε。 |
| 数学结论 | 区间长度为正，前一阶达到目标，终点正阶小于 r。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Phase.reach`](../ILeanSafeAutonomyCBF/Recovery/Phase.lean#L113) |
| 适用限制 | 下一段仍需独立核实新初值和输入能力。 |
| 验证状态 | ✅ Lean 4 已验证 |

## 第 8.2.3.2 节 · 多阶段恢复、时限与切换

<a id="foc-232"></a>

### FOC-232 · 低阶数据一致时正阶不变

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Degree agreement below the highest order |
| 来源 | [第 8.2.3.2 节 · 多阶段恢复、时限与切换（项目补充定理）](Chapter8Coverage.md#finite8232) |
| 数学假设 | 在给定时刻两组数据的 0 至 m−1 阶一致。 |
| 数学结论 | 两组正阶相同。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.positiveDegree_congr`](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean#L24) |
| 适用限制 | 允许最高阶单侧值不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-233"></a>

### FOC-233 · 同一导数序列的阶段拼接

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Prepending a phase on the same jet |
| 来源 | [第 8.2.3.2 节 · 多阶段恢复、时限与切换（项目补充定理）](Chapter8Coverage.md#finite8232) |
| 数学假设 | 给定下一段序列，当前起始正阶匹配，正目标且时长按目标缺口与净速率计算。 |
| 数学结论 | 前接该阶段后段数增加一，预算加上本段时长。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Steps.cons`](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean#L49) |
| 适用限制 | 一般构造还允许最高阶单侧值不同。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-234"></a>

### FOC-234 · 多阶段累计时间恒等式

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Elapsed time of a phase sequence |
| 来源 | [第 8.2.3.2 节 · 多阶段恢复、时限与切换（项目补充定理）](Chapter8Coverage.md#finite8232) |
| 数学假设 | 给定任意段数的合格阶段序列。 |
| 数学结论 | 终时不早于初时，二者相差累计预算。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Steps.elapsed`](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean#L58) |
| 适用限制 | 预算含各段正目标，不等于最短恢复时间。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-235"></a>

### FOC-235 · 段数与终点正阶上界

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Rank and step count bound |
| 来源 | [第 8.2.3.2 节 · 多阶段恢复、时限与切换（项目补充定理）](Chapter8Coverage.md#finite8232) |
| 数学假设 | 给定分阶段证书。 |
| 数学结论 | 终点正阶加段数不超过初始正阶。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Steps.rank_bound`](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean#L65) |
| 适用限制 | 允许一次下降多级，空序列也适用。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-236"></a>

### FOC-236 · 达到段数上界时严格恢复

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Strict recovery after exhausting the rank bound |
| 来源 | [第 8.2.3.2 节 · 多阶段恢复、时限与切换（项目补充定理）](Chapter8Coverage.md#finite8232) |
| 数学假设 | 阶数为正，实际段数至少等于初始正阶。 |
| 数学结论 | 终点原始安全值严格为正且终时等于初时加累计预算。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Steps.finish`](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean#L78) |
| 适用限制 | 存在跳阶时可更早停止。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-237"></a>

### FOC-237 · 分段执行的原始输出连续性

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Continuity of the physical output across phases |
| 来源 | [第 8.2.3.2 节 · 多阶段恢复、时限与切换（项目补充定理）](Chapter8Coverage.md#finite8232) |
| 数学假设 | 阶数为正，给定阶段序列。 |
| 数学结论 | 原始输出在整个闭时域连续。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Steps.continuous`](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean#L83) |
| 适用限制 | 不要求重置的辅助函数跨段连续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-238"></a>

### FOC-238 · 累计时限内的首次接触

| 属性 | 内容 |
| --- | --- |
| 英文名称 | First contact before the cumulative deadline |
| 来源 | [第 8.2.3.2 节 · 多阶段恢复、时限与切换（项目补充定理）](Chapter8Coverage.md#finite8232) |
| 数学假设 | 合格阶段序列，阶数为正，初值为负，终值严格为正。 |
| 数学结论 | 存在严格早于累计期限的首个零点，此前始终为负。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Steps.first_contact`](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean#L94) |
| 适用限制 | 不单凭此结论断言首次触零后不再越界。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-239"></a>

### FOC-239 · 恢复后普通高阶安全链保持

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Safety after restarting the ordinary high-order chain |
| 来源 | [第 8.2.3.2 节 · 多阶段恢复、时限与切换（项目补充定理）](Chapter8Coverage.md#finite8232) |
| 数学假设 | 相对阶 m 为正，阶段序列的段数至少为初始正阶，后段第零层接续、各高层初值非负，实际递推导数、增益符号与末行成立。 |
| 数学结论 | 后段第零层至 m−1 层在给定闭区间内非负。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.Steps.safe_after`](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean#L114) |
| 适用限制 | 不会自动构造后段解或合法反馈。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="foc-240"></a>

### FOC-240 · 从局部可延续性推出多阶段有限时间恢复

| 属性 | 内容 |
| --- | --- |
| 英文名称 | Finite-time recovery from local continuation |
| 来源 | [第 8.2.3.2 节 · 多阶段恢复、时限与切换（项目补充定理）](Chapter8Coverage.md#finite8232) |
| 数学假设 | 相对阶 m 为正，起点属于重启集合。每个正阶非零且时域充足的重启点都能在 L 内完成下一正目标阶段并回到该集合，L 非负且初始剩余时域覆盖初始正阶乘 L。 |
| 数学结论 | 存在一组连续阶段，段数不超过初始正阶，累计时长不超过初始正阶乘 L，且终点在给定时域内，终点安全值严格为正。 |
| Lean 声明 | [`SafeAutonomyCBF.Recovery.recovery_by`](../ILeanSafeAutonomyCBF/Recovery/FiniteTime.lean#L141) |
| 适用限制 | 针对给定实际导数序列，不要求预先给出终态符号，不承诺任意系统均可延续。 |
| 验证状态 | ✅ Lean 4 已验证 |

<a id="maintenance"></a>

## 索引维护规则

1. **确定范围。** 收录 `ILeanSafeAutonomyCBF` 主库中公开具名的定理和引理。定义与结构见[现有声明的归属](Architecture.md#migration)，示例和反例见[使用指南](LibraryUsage.md)和[假设清单](Assumptions.md)。私有证明、结构投影和 Lean 自动生成的辅助声明不单列。
2. **分配编号。** 在对应主题内顺延编号，采用大写字母、短横线和至少三位数字。一个声明一个编号，原书同一命题的不同版本各有编号。新增主题可用新前缀。编号用于稳定引用，不替代原书编号。
3. **登记与修订。** 复制同类条目的锚点、三级标题和表格，更新页首导航。锚点为编号的小写形式。改名或移动时保留编号，同步更新完整声明名和源码行链接。按[入库规则](TheoremAdmission.md#chapter-membership)独立维护[章节清单](TheoremChapters.tsv)，跨章归属逐章记录。删除或合并时移除旧条目和失效链接，在[变更记录](#history)中注明去向，已使用编号不再分配。
4. **验收。** 按[定理入库流程](TheoremAdmission.md#verify)运行 `lake test`、内核重放和下游验证。自动检查核对声明覆盖、编号与声明唯一性、锚点、条目字段、源码位置、总入口可见性和编号历史。遇到漏登或行号变化时，检查输出会给出应填写的 Lean 声明行。由研究者复核名称、来源、假设、结论、适用限制与验证状态。涉及原书进度时同步[验收清单](BookMap.md#update)。对[第 3 章](Chapter3Coverage.md#update)、[第 4 章](Chapter4Coverage.md#penalty)、[第 5 章](Chapter5Coverage.md#online)、[第 6 章](Chapter6Coverage.md#update)、[第 7 章](Chapter7Coverage.md#update)和[第 8 章](Chapter8Coverage.md#update)，在“来源”栏分别链接每个适用小节，确保各节都有该编号的回链。运行[文档与架构检查](TheoremAdmission.md#evidence-checks)，逐项复核结果。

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

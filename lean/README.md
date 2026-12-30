# Lean 4 证明地图

该工程把数学规格、算法不变量和底层程序分开。推荐从 [FiniteRun](Charge/FiniteRun.lean) 末段、[Tight](Charge/Tight.lean) 末段以及 [Witness](../independent/unbounded-review/Witness.lean) 的 `terminal_separation` 读起。编译器为 Lean 4.33.1，数学库锁定于 [mathlib4 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)。库源码和缓存不计为本轮证明，也不装入交付包。

## 一次复验

已在本机准备好同版本 Lean、leanchecker 和 Mathlib 时，从包根执行下列命令。`R15_MATHLIB_PATH` 取含 Mathlib 及其依赖各个 lib/lean 目录的标准搜索路径，也可直接传入 `LEAN_PATH`。检查脚本会过滤含本工程对象的目录。

~~~sh
work=$(mktemp -d)
python3 -B reproduce/lean.py "$work/r15-proof-result"
~~~

若无缓存，可在空白解包副本用免费工具链按锁文件准备。新目录名可自选。此准备步骤可能下载开源依赖，正式重放脚本本身不会安装软件。

~~~sh
cd lean
lake exe cache get
lake build Charge
cd ..
work=$(mktemp -d)
python3 -B reproduce/lean.py "$work/r15-proof-result"
~~~

`lake build Charge` 只构建主库。上面的最后一行会在全新临时目录另编主库与独立附录，逐文件传 `-j2 -DwarningAsError=true -DautoImplicit=false`，要求总入口恰好覆盖所有主模块。独立附录不需要历史仓库。脚本使用 [Audit.lean](Audit.lean) 的全声明检查，对临时副本加入独立文件名的精确集合。遍历按环境中声明的来源模块判定，包括私有辅助声明和自动生成方程。逐条执行 `collectAxioms`，检查没有项目新增公理，传递依赖仅可为 Lean 标准的 `propext`、`Classical.choice`、`Quot.sound`。另有源码拒绝清单及逐模块内核重放。总入口的重放会连带同名前缀模块，脚本要求输出逐项等于待验集合，附录另验。日志中的 theorem 数包含系统生成的声明，不能当作同等数目的科研定理。

[运行收据](../evidence/formal/receipts.json) · [模块计数](../evidence/formal/modules.tsv) · [逐声明依赖](../evidence/formal/axioms.tsv) · [具名输出](../evidence/formal/named.txt)

本版统一检查含 49 个主库模块、12 个独立附录模块及总入口，一共 62 个具名重放。61 个含定理的模块共有 4,933 个声明，其中 2,919 个为定理型声明。总入口只负责导入。核验收据中的模块集和声明数通过独立的 `reproduce/verify.py` 逐行重算。

[英文逐项对应](CORRESPONDENCE.md) 把 102 组主张定位到 307 个不同声明，全文的计算模型和形式化边界另列。[Signatures.lean](Signatures.lean) 遍历同一组模块，[实际类型表](../evidence/formal/signatures.tsv) 逐条与依赖表按模块、标识及定理标志对齐。2,517 条有源码范围，起止行 0 表示没有可用范围。类型字符串来自 Lean 的标准显示，略去证明参数、宇宙层级，不能代替原定义。可识别的本地 Git 依赖会检查版本，已有的编译缓存及工具链仍属信任输入。

## WW 连续生产

全部单期库存、需求、产量、单位价格、持有成本和批费为实数，批数上限为自然数。时期从 0 编号，`Plan` 构造的产量表逆序排列。`Series` 的输入为无限序列上的函数，以任意有限前缀陈述。有限实例可在尾端补可行的下一单价使最后斜率为零，此项不影响终存为零的账单。无界仓库在主工程可用逐前缀累计产能作有限非约束上界。

| 文件 | 形式化内容与关键入口 |
|---|---|
| [Batch](Charge/Batch.lean) | `Shape` 使用单调、左侧逼近及 q 差单调。`Shape.cut` 从实上确界得到切点分类，包括平段等号。`batch_lower`、`batch_delta`、`Shape.batch` 给出最小批数选择的最优值、相隔 q 的增量恒等式和形状封闭。 |
| [Tilt](Charge/Tilt.lean) | 横移、左侧常值扩展、非负仿射斜率注入保持不变量。 |
| [BatchPlan](Charge/BatchPlan.lean) | `Series.Plan` 从库存守恒、生产和库存界、真实上整批数定义。`made_count` 排除空付费。`feasible` 是任意指定终存的可行性充要条件。`recover` 和 `Plan.minimal` 给出达到与对全体可行方案的下界。 |
| [Mixed](Charge/Mixed.lean) | `offer_ok`、`debit_eq`、`fold_ok`、`inject_ok` 在半开累计函数上证明批量提升、扣款、折回与注入。`state_ok` 和 `trace_ok` 连接此规格与连续 Bellman 值。`Charge.WW.Series.optimized` 说明每个可行前缀的恢复表是一份具有正确真实账单的计划，且费用不超过任何同端点计划。 |
| [Delayed](Charge/Delayed.lean)、[IntegralTrace](Charge/IntegralTrace.lean) | `causal` 证明存储框架只依赖已见行，`stop` 在可行前缀后判定下一期，`optimal` 覆盖实际账单及逆向追踪。`integer_optimum` 只要求批量和需求整数，向下取整阈值仍恢复连续模型的一份整数最优计划。 |
| [Marks](Charge/Marks.lean) | 对有序仿射标记证明和、切割、封口、重启及平移。`split_move` 使用切点标记和在其位置的两侧界，切点同位组在这个引理中先合并，斜率条件为每个标记前缀非负。 |
| [Locate](Charge/Locate.lean) | 对正长度段才要求真实斜率非负，同位标记内部允许临时负斜率，单个原子仍须非负。`branch` 证明仅用左子树末键与系数和即可跳过或下钻。`locate_spec`、`cutoff` 证明严格首超、插值和最后弱可负担点的正确性，覆盖整行闭合条件。 |
| [Slice](Charge/Slice.lean)、[Row](Charge/Row.lean) | 直接从 `Ordered` 行出发，按键或质量切分。不要求已有切点、先合并同位组或并列中间斜率非负。`key_read`、`mass_rows` 给实际累计和与线性标记增长，`ValidRow.meld` 给有序表合并封闭性。 |
| [FiniteOffer](Charge/FiniteOffer.lean)、[Coalesce](Charge/Coalesce.lean)、[FiniteFold](Charge/FiniteFold.lean) | 不预知切点的有限列表更新。正费用超额右移，不足补端点。零上限时保留在可达域之外才起效的补项也安全。折回通过读出并平移所有小于需求的质量，重复 ⌈需求/批量⌉+1 次。同位合并后每轮只可能在两个边界多出标记。|
| [DirectFold](Charge/DirectFold.lean) | `Window.pieces` 给宽度为 q 的行一次切分和两种商。`equivalence` 给任意合法行分解的扣费、全域累计函数和当步长度。`every_input` 证明任意有效输入、任意允许的首行偏移都有只列正质量行的表示。`DirectRun.realizable` 与 `DirectRun.optimal` 给逐期可选分行下的实际计划最优性。分解存在性证明可经过空行，快速定位非空行的时间和整个运行的标记长度未由此推得。 |
| [Horizon](Charge/Horizon.lean) | 有限期表只需比较期内相邻单价。以真实产量和向上取整收费定义 `Physical`。任一期可选择无界、交货前存量上界、期末上界。有效上界为负需拒绝，反向等价只用于已过此检查的前缀。`optimal` 允许原始可行见证以正库存结束。`activation` 给单批产量域上自然数许可与二元实际开机的对应。 |
| [FiniteRun](Charge/FiniteRun.lean) | `simulate`、`optimal`、`integer_optimum`、`space` 贯通有限列表与实际产量。每次完成后的标记加决策不超过 13n 项。实数运算和上取整是数学原语，此规格无法直接提取为数值程序。未给出相同于快速树的运行时间，也没有用列表长度推断分配器峰值。 |
| [Illustration](Charge/Illustration.lean) | 从三行图例推出第三次读到的切点 5/2、回溯顺序 [4,0,1] 和最低费用 11/2。 |
| [Envelopes](Charge/Envelopes.lean) | 生产累计量上下界的运行最大值变换、固定账单差与全部实体方案一一对应，要求指定结束点。另核需求前仓容的换算。 |
| [Discount](Charge/Discount.lean) | 单批且每期需求不超过一批，按时间反向取闲置量。与恰在订货上限给予全量折扣的固定期末模型双向换算。零库存时账单差等于给定常数。未把原前向前缀的结果转成反向模型的前向前缀。 |
| [Density](Charge/Density.lean)、[IntegerMarks](Charge/IntegerMarks.lean)、[Encoding](Charge/Encoding.lean) | 抽象多行列密度在分割、合并、注入和删除下的账本，整数标记的局部保持性，插值分母界和整数键公式。代码还需证明调度这些操作的次序及机器范围。 |
| [QuoteStep](Charge/QuoteStep.lean)、[QuoteShape](Charge/QuoteShape.lean)、[QuoteRun](Charge/QuoteRun.lean) | 三个可能重复的表项、两个阈值和任意窄仓单调总报价的跨期正确性。有限报价表可在上限后延拓为常数。另建真实收费的 `Plan`。此处的中间规格用了下一期价格。 |
| [QuoteStream](Charge/QuoteStream.lean) | 对真实费用曲线延后归一化，`causal`、`match_run`、`optimal_online` 只接收本期数据和最多三个总价。可回溯，并不要求立即承诺生产。状态仍有抽象函数字段。 |
| [Narrow](Charge/Narrow.lean)、[Prices](Charge/Prices.lean) | `two_pieces` 给出窄库公式，`gap_retirement` 给出跨块扫描可退役性。`price_minimum` 给任意非降报价的局部最优选择与前库存，含饱和情形。 |
| [Bounds](Charge/Bounds.lean) | `key_strict`、`key60` 证明有分母上界时的编码保序。`Pack.size` 从相邻不可合并得出块数界。`Scans.amortized` 为有界新生和边界访问的扫描账。 |
| [Multiplicity](Charge/Multiplicity.lean)、[Grid](Charge/Grid.lean) | 从相同 `Series.Plan` 和实际最优值出发。`multiplicity_test` 证明三价为 1 时的下界和等号充要条件。`Charge.WW.Grid.count` 对任意库存上界函数证明接受集恰有 \(M^n\) 个点，每个点所在的连通分支是单元素集。 |

`Mass` 是累计函数，不要求构造测度论库中的 Borel 对象。`debit` 用有限和给出数学定义，`readCut` 是上确界。快速实现通过树聚合避开逐格求和。上表中的标记定理与聚合搜索是局部精化引理。还没有把每次折回、分组、动态旋转、内存回收连接成逐指针可执行的 Lean 程序。分母界的切分与密度引理已形式化，整台有行号、延迟位移和重复键合并的数据结构如何始终满足这些前提仍由论文证明。

## 最优性证书与调度

| 文件或组合 | 覆盖范围 |
|---|---|
| [Point](Charge/Point.lean)、[Weights](Charge/Weights.lean)、[Step](Charge/Step.lean) | 实数点的核函数、后缀质量分配、分裂和缺口、按期更新及最优值递推。 |
| [Signed](Charge/Signed.lean)、[Shutdown](Charge/Shutdown.lean) | 任意带符号时钟收益的截零、剪除、最优性和证书。纯开机证书核算物理计划实际零产期集合，未使用的免费许可无影响。 |
| [Plan](Charge/Plan.lean)、[Sections](Charge/Sections.lean) | `Charge.exact` 从初钟与有效输入证明值和回溯。`packed_play` 把区间数约束转回可行执行。 |
| [Stock](Charge/Stock.lean)、[Schedule](Charge/Schedule.lean) | `Warehouse.stock_exact` 处理有符号补给、变容量、补后截顶再整付。`possible` 判定可行。`agreeable` 与 `optimal_schedule` 对同序的时间窗处理可选等工时作业。 |
| [Accounting](Charge/Accounting.lean)、[Ledger](Charge/Ledger.lean)、[Cover](Charge/Cover.lean) | 标签分配守恒、最后折回记账、覆盖补价和弱对偶。`certified` 证明输出与可行选择同价并有至多 \(2n\) 条价格。标签历史是证明用信息。 |
| [Tight](Charge/Tight.lean) | `Charge.Check.sound`、`complete`、`generated` 证明基于选中项数和乘法的紧性判据、覆盖与同价核验。此处验证一份末计划，不能用它证明任意外部前缀序列。 |
| [Lots](Charge/Lots.lean)、[ShortStep](Charge/ShortStep.lean)、[ShortRun](Charge/ShortRun.lean) | 纯开机费的实物库存与关闭时钟、窄重叠一步阶梯递推、计划恢复、最优性和向生产的转译。 |
| [Trie](Charge/Trie.lean)、[Shared](Charge/Shared.lean) | 固定深度抽象树的合并、切割、虚拟占用及 `from_empty` 工作计数。`Shared.space` 在 AVL、互异标记与间隔前提下给不同子树数下界，具体旧树的这些前提由论文和计数程序另核。 |

## 独立附录

本目录所称“独立附录”指仓库内各个补充证明模块。论文[附录 A](../paper/comparison.tex)关于成本与模型包含的比较采用纸面证明，未在这些模块中形式化。

- [Rotation](../independent/structure/Rotation.lean)、[Virtual](../independent/structure/Virtual.lean)、[Kernel](../independent/structure/Kernel.lean) 验证二叉插入、局部重置比例、对数高度、累计旋转规模、压缩树虚拟占用、固定宽度的中心压缩与交换论证中的计数引理。其对象是数学树和路由序列。[独立说明](../independent/structure/README.md) 区分这些引理与真实数据结构。
- [Pivot](../independent/unbounded-review/Pivot.lean) 和 [Witness](../independent/unbounded-review/Witness.lean) 为无仓储上界、单批正费用的下界构造。库存确定各生产量，费用用实际开机指示，配套补证 [WITNESS.md](../independent/unbounded-review/WITNESS.md) 覆盖原闭盒公式的两个方向、匹配计划、任意允许的上界至少一批、正持有费扰动、最小值取得和 `terminal_separation` 的至少 \(m!\) 个不同连通分支。该附录的物理计划类型独立于主库 `Series.Plan`，批量已归一化为 1。无上界在这个附录中直接建模。
- [Paired](../independent/paired/Paired.lean) 的[分支证明](../independent/paired/PAIRED.md)从连续库存可达和段约束开始，`serial_equiv`、`true_minimum` 对应时序与真实费用，`accepted_iff` 和 `exact_count` 证明整个外框中接受集恰为开盒并，连通分支数为 \((d!)^B\)。`chosen_count`、`dim_scale` 和 `count_growth` 给期数、维数和阶乘的数量界。该附录与主库的数学等价另由论文说明。
- [Surcharge](../independent/pricing/Surcharge.lean) 的[归约说明](../independent/pricing/README.md)给出 `Source.subset_iff`、`Source.productionEquiv`、`Source.result_iff`，分别对应正整数子集和与实际生产双向判别、达预算向量一一对应以及最优库存表。还包括可行实计划到不增费整数证书、整数核验器、数据尺度和 \(N(Q+1)^2\) 个候选转移的计数。没有把计数当作机器时间。
- [多机说明](../independent/machines/MACHINES.md) 对应 `Machines`、`Bridge`、`Execution`、`Perturbation`、`Face`。自然数离散模型的循环分机、区间容量、差约束、最佳性与最优面判据在相应假设下给出。外部最小费用流算法、实际网构建时间、任意实数输入的所有步骤没有以此形式化。

**未作形式化的主要部分。** Ben-Or 计算树下界定理、参数对数的渐近换算、SUBSET SUM 的外部 NP 完全性结论、构造程序的运行时间、全部指针精化、机器位宽和真实时间空间。最终完整集合以本目录主重放的收据为准。

# 小仓库单次末值归约的 Lean 证明

[Paired.lean](Paired.lean) 是 [lower.tex](../../paper/lower.tex) 窄仓库节的独立数学模块，只导入 Mathlib。命名空间为 `Charge.Paired`。以下定理的 `Data.` 前缀均位于此命名空间内。此前的 [Python 连续生产裁判](README.md) 和存档计数保持不变。

## 接受集的精确刻画

设 \(d\ge1\)、\(B,r\ge0\) 为整数，\(0<H<q\)，\(q-H\le\sigma\)，\((4d+3)\sigma<H\)。共有 \(B\) 组，每组有 \(d\) 个实变量。闭输入域为 \([2\sigma,(4d+2)\sigma]^{Bd}\)。记

\[
  n=2B(4d+2)+r,\quad a=4B+r,\quad K=1+a+nH,\quad
  T=K\,2B\,d(d+1)+a.
\]

全部时期最多生产一批 \(q\)，单位生产费与库存费均为 1。两期辅助生产后接一个 \(4d\) 期主块，每组先用原块，再用反射块，末尾接 \(r\) 个余期。`Data.serial` 给出按先后次序编号的实际需求与开机费。给定期初、期末空仓及每期库存上限 \(H\)，令 \(V\) 为这一个实例的最小总费用。写 \(S=\sum_i(D_i+f_i)-V\)。

**`Data.accepted_iff` 和 `Data.outside_gap`** 证明了输入域内的二分结论。若每组各存在一个排列 \(\pi_g\)，使所有坐标都满足

\[
  (4\pi_g(i)-1)\sigma < X_{g,i} < (4\pi_g(i)+1)\sigma ,
\]

则 \(S\le T\)。其余情形均有 \(S\ge T+1\)。这里数学秩为 \(1,\dots,d\)，Lean 用 `Fin d` 的值加一。排列把坐标映到其秩。`Data.component_eq` 和 `Data.exact_count` 进一步证明每个开产品盒恰是一个连通分支，接受集**恰有 \((d!)^B\) 个连通分支**。`Data.oracle_count` 把相同结论转到任意给出真实串行最小费用的末值函数，仅要求该函数在闭输入域内正确。

### 从盒面扩展到整个补集

固定一组，按 \(x_{(1)}\le\dots\le x_{(d)}\) 排序，相等时允许任选次序。写 \(y_j=(4j-1)\sigma\)。若某个 \(x_{(j)}\le y_j\)，取满足此式的**最大秩** \(k\)。前 \(k\) 个值均不超过 \(y_k\)。若存在更高的秩 \(j\)，该值严格大于 \(y_j\ge y_k+4\sigma\)。因此把所有顶点中偏移量不超过 \(y_k\) 的顶点标出后，每个未标顶点的偏移量都至少为 \(y_k+q-H\)。右侧恰有 \(k-1\) 个高顶点被标，左侧恰有 \(k\) 个。标记之差给出二元闭机模式，全部段约束成立，主块真实节费比基线多一单位。见 `Data.sorting`、`Data.cut_of_violation`、`Data.change_valid`、`Data.mark_difference`、`Data.cut_witness`。

若有上界违规，在反射变量 \(4(d+1)\sigma-x_i\) 上反转原排列，即得到下界违规。若两侧都没有违规，按秩配对对每个竞争计划给出基线上界。排序仅用于证明，构造查询行无需排序。每组原块和反射块同处一个时间轴，任何一个块的改善都可与全部其他块的基线拼接。扣除最多 \(nH\) 的库存费仍比阈值至少高一单位。这个论证同时处理等号、重复坐标、离所有盒都很远的输入以及多个组同时违规。

## 从原始费用到拓扑计数

| 结论 | 主要声明 |
|---|---|
| 主边费用独立于匹配。零起始边号 \(t\) 的未放大边权是 \(\min(d,\lfloor t/2\rfloor+1)-\min(d,\max(0,\lfloor t/2\rfloor-d))\)。任意排列皆可用于对真实闭机量求和。 | `weight_matching`、`weight_formula`、`baseline_score`、`gains` |
| 固定二元模式，入口可在 \([0,H]\) 中选择。前向递推给出全部可达端点，每个前缀上界非负等价于全部段约束。 | `Data.reach_iff`、`Data.expanded`、`Data.recurrence_iff` |
| 后缀最小值给出反向库存递推及空仓出口。每个许可开机的时期都能实际正产，闭机掩码精确实现。 | `Data.segment_sufficiency`、`Data.segment_iff`、`Data.exact_of_reach` |
| 任意入口和出口库存的局部上界。基线及每个下界面的改善计划。上界面用反射。 | `Data.rank_bound`、`Data.baseline`、`Data.face_witness`、`Data.reflect_face` |
| 两个辅助期从零库存到达任意所需入口。对手允许跨块携带库存。整条序列的名义额减费用等于实省开机费减库存费。 | `Data.assemble_ok`、`Data.extract`、`Data.original_bill`、`Data.upper`、`Data.amplify`、`Data.improved` |
| 固定须闭机的时期，取可行库存函数的逐点下确界。差分不等式保留，额外闭机不会涨价。再在有限个掩码间取最小，故最优值取到。 | `Data.floor_family`、`Data.floor_cost`、`Data.minimum` |
| 交错块的时期与 `Fin n` 双射。每行前后库存恰相隔一期。序列库存与块索引库存可双向转换，**全部可行费用集合相同**。 | `clock`、`Data.consecutive`、`Data.linear_ok`、`Data.read_ok`、`Data.serial_equiv` |
| 串行费用直接使用 \(u_i+s_i+f_i\lceil u_i/q\rceil\)。全部需求在 \((0,q)\)，开机费严格正。串行最小值与上述测试相同。 | `Data.serial_inputs`、`Data.one_batch`、`Data.true_minimum`、`Data.serial_test` |
| 盒面全部排除，开盒全部接受。盒内每点以线段连接中心，盒互不相交。 | `Data.no_boundary`、`Data.inside_accepted`、`Data.component_eq`、`Data.unique_box` |

## 归约的有限数量界

取 \(\delta=q-H\)，\(\sigma=\delta\)，\(d=\min(\lfloor n/16\rfloor,\lfloor H/(8\delta)\rfloor)\)，\(B=\lfloor n/(8d+4)\rfloor\)，\(r=n\bmod(8d+4)\)。当 \(d\ge2\) 时，`chosen_count` 证明宽度参数有效，所造时期数正好为 \(n\)，且 \(1\le B\)、\(8Bd\le n<20Bd\)。对所有 \(d\) 包括零，`dim_scale` 给出

\[
 8d\le \min(n,H/\delta)<16(d+1).
\]

对有效实例设 \(C\) 为接受集连通分支数，`count_growth` 给出 \(d^{Bd}\le C^2\)。证明将阶乘正序和倒序配对，每对乘积至少为 \(d\)。

**证明边界**。本模块独立定义连续库存、生产和费用，已证明与本模块内单时间轴、向上取整收费的串行模型等价。未在 Lean 中连接到主工程的 `Series` 或 C++ 实现，未形式化 Ben-Or 外部定理、计算树构造与成本、实数对数渐近运算或整数机器复杂度。这里没有从连通分支数直接推出整数输入模型下界。掩码有限枚举、排序与逐坐标下确界仅用于数学证明。

## 单模块复验

使用 Lean 4.33.1 和工程固定版本的 Mathlib。把 `LEAN_PATH` 设为 Mathlib 与依赖的已编译目录，从本附录目录执行，输出写入新临时目录。下列命令采用主工程 `Audit.lean` 的同一声明检查，仅把导入及筛选目标切换至 `Paired`。

~~~sh
set -e
out=$(mktemp -d)
cp Paired.lean "$out/"
cp ../../lean/lean-toolchain "$out/"
sed -e 's/^import Charge$/import Paired/' \
    -e 's/(`Charge).isPrefixOf md/(`Paired).isPrefixOf md/' \
    ../../lean/Audit.lean > "$out/AuditPaired.lean"
(
  cd "$out"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  lean -j2 -DautoImplicit=false -DwarningAsError=true -o Paired.olean Paired.lean
  lean -j2 -DautoImplicit=false -DwarningAsError=true AuditPaired.lean > audit.tsv
  head -1 audit.tsv
  leanchecker -v Paired
)
~~~

本地复验通过。20 条主要结论各自打印依赖。全模块检查 532 个声明，其中 342 个为定理，计数含自动生成和私有声明。依赖并集仅 `propext`、`Classical.choice`、`Quot.sound`。内核重放输出 `replaying Paired`。这次 arm64 macOS 复验中，编译、声明审计、内核重放分别约 3.90、8.39、3.69 秒，三个子进程最大驻留集约 2.16 GiB。这里记录的是证明复验资源。

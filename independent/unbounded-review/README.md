# 无库存上界的终值归约独立复审

审查对象为 [无库存上界的 WW 归约](../unbounded/README.md)。未发现该下界在所述计算模型下的数学漏洞。下文从库存方程重新推导证书，给出一条无需取整、无需周期分段的证明，进而确定**未扰动最优值在每个完整闭盒上的精确公式**。该公式同时说明原面上改进量恰好最优。它只讨论该归约的结构化实例。

## 1. 记号与结论

取 $m\ge1$，主段 $4m$ 期，最前可补 $r\in\{0,1,2,3\}$ 期。产能 1、允许不满产，正产量固定费、单位生产费 1、无积压、无弃置、首尾空库存。定义
\[
 \sigma=\frac1{4(m+1)},\qquad \epsilon=\frac{\sigma}{2m},\qquad
 h=1+\epsilon,\qquad c_j=4j\sigma,\qquad y_j=c_j+\epsilon\quad(1\le j\le m).
\]
另设 $R_0=E,\ y_0=0$。主段顶点即期末，依次为 $L_1,0,\ldots,L_m,0,R_1,0,\ldots,R_m,E$，各 $0$ 互异。$u_{L_i}=x_i,\ u_{R_j}=y_j$，其余偏移零。主段首需 $\sigma$，其后边 $v\to v+1$ 的需求为 $1-b_v+u_v-u_{v+1}$，其中 $b_v$ 是正偏移顶点的指示量。未扰动问题只在 $L_i$ 收单位持有费 $h$。

右端质量可按以下前缀表示，令 $P_0=0$，
\[
 P_j=mh y_j-\epsilon j\quad(1\le j\le m),\qquad
 P_{m+1}=m,\qquad r_j=P_{j+1}-P_j \quad(0\le j\le m).
\]
于是总质量为 $m$，尾和 $\sum_{\ell\ge j}r_\ell=mh(1-y_j)-\epsilon(m-j)$，与原构造相同。由于相邻偏移间隔至少 $4\sigma$，$r_j>0$ 对 $j<m$ 成立。末项 $r_m=mh(1-y_m)>0$。顶点系数在左顶点为 $1$，右顶点为 $-r_j$，其余为零。每个真非空前缀的系数和均正，给出下一期的开机费。主段首期开机费为 1。对应基准主段首产 $\sigma+x_1$，后续生产 $1-b_v$，库存即各 $u_v$，未扰动总费用记为 $B(x)$。

给定排列，$i_j$ 为目标 $j$ 所在的**从 1 起算的左侧时间**，即 $L_{i_j}$，而非主段实际期号 $2i_j-1$。考虑完整闭盒
\[
 c_j-\sigma\le x_{i_j}\le y_j,\qquad
 \Delta_j=y_j-x_{i_j}\quad(1\le j\le m).
\]
记未扰动最优总费用为 $V_0(x)$。以下公式在无库存上界、或增加任意 $H_t\ge1$ 的期末容量约束时均成立。
\[
 \boxed{\displaystyle V_0(x)-B(x)=
      \min\left(0,\ \min_{1\le j\le m}\{h\,i_j\,\Delta_j-\epsilon\}\right).}
\]
特别地，排列中心的每个 $\Delta_j=\epsilon$，最优值为 $B(x)$。只要碰到一个上侧面，就有 $\Delta_j=0$，最优值恰为 $B(x)-\epsilon$。没有碰面也可能产生严格改进，判据是至少一个 $\Delta_j<\epsilon/(h\,i_j)$。

## 2. 任意计划的整数证书

从任意可行计划取 $e_v$ 为边 $v\to v+1$ 所指时期的停产指示，$z_1=0$，$z_{v+1}-z_v=e_v-b_v$。库存为 $s_v$。单位生产费对全时域所有可行计划相同。主段首期必开。对其后开机费分部求和可得相对基准的未扰动费用增量
\[
 C-B=\sum_{i=1}^m[z_{L_i}+h(s_{L_i}-x_i)]-\sum_{\ell=0}^m r_\ell z_{R_\ell}.
 \tag{1}
\]
事实上开机费增量为 $\sum_{v<4m} f_{v+1}(b_v-e_v)$，边的系数为顶点系数前缀和，最末总和为零。由生产至多 $1-e_v$ 得
\[
 s_{v+1}+z_{v+1}-u_{v+1}\le s_v+z_v-u_v.
 \tag{2}
\]
这个不等式允许开机后不满产。

取 $j\in\{0,\ldots,m\}$ 使 $z_{R_j}-y_j$ 最大，设 $b=z_{R_j}$。因为全部 $y_\ell$ 位于 $[0,1)$ 且递增，整数性给出 $z_{R_\ell}\le b-\mathbf1_{\ell<j}$。于是
\[
 \sum_{\ell=0}^m r_\ell z_{R_\ell}\le mb-mh y_j+\epsilon j .
 \tag{3}
\]
尤其当最大值取在末端 $E$ 时，右式就是 $mb$。末端项和所有真右端用同一套不等式。式 (2) 给每个左端
$s_{L_i}\ge x_i+b-y_j-z_{L_i}$。

**局部整数引理。** 若 $k,z$ 为整数，$h\ge1$，$hw\le1$，且 $s\ge0$、$s\ge w+k-z$，则
\[
 z+hs\ge k+hw .
\]
当 $z\le k$ 时，多出的 $(h-1)(k-z)$ 非负。当 $z>k$ 时，$z\ge k+1\ge k+hw$。尤其允许 $w<0$。

若 $0\le Y$，$x_i\le1-\epsilon$，且 $s_{L_i}\ge x_i+b-Y-z_{L_i}$，可取任意 $d_i\in\{0,1\}$，只要求 $d_i=1$ 时 $x_i+\epsilon\le Y$。在引理中代入 $k=b-d_i$、$w=x_i-Y+d_i$，此时 $hw\le h(1-\epsilon)=1-\epsilon^2\le1$。故
\[
 z_{L_i}+h(s_{L_i}-x_i)\ge b-hY+\epsilon d_i .
 \tag{4}
\]
取 $Y=y_j$、$d_i=\mathbf1_{x_i+\epsilon\le y_j}$，由 (1)、(3)、(4) 即得
\[
 C-B\ge\epsilon\bigl(\#\{i:x_i+\epsilon\le y_j\}-j\bigr).
 \tag{5}
\]
只需端点条件即有此界，排列中心的计数恰为 $j$。整个闭盒上的计数至少 $j-1$。此证明中不需要为任意实数构造可行的潜在平移，也不需要对取整函数的跳点分类。

## 3. 精确公式的下界

若 $j=0$，由 (5) 立即得到 $C\ge B$。设 $j\ge1$，$k=i_j$，给各左端固定 $d_i=1$ 当且仅当其目标小于 $j$。恰有 $j-1$ 个这样的左端，且
\[
 d_i=1\ \Longrightarrow\
 x_i\le y_{j-1}\le x_k-(3\sigma-\epsilon)\le x_k-\epsilon.
\]
因此 (4) 中 $Y$ 取 $y_j$ 或 $x_k$ 均满足坐标条件。

* 若 $z_{L_k}\le b-1$，直接代入 $s_{L_k}\ge x_k+b-y_j-z_{L_k}$ 可得
$z_{L_k}+h(s_{L_k}-x_k)\ge b-hy_j+\epsilon(b-z_{L_k})\ge b-hy_j+\epsilon$。因此相比对该点取 $d_k=0$ 多出至少 $\epsilon$。其他点照用 (4)，与 (3) 相减得 $C-B\ge0$。
* 若 $z_{L_k}\ge b$，则所有 $i\le k$ 都由 (2) 得到
$s_{L_i}+z_{L_i}-x_i\ge s_{L_k}+z_{L_k}-x_k\ge b-x_k$。在这 $k$ 个点应用 (4) 时取 $Y=x_k$，其余仍取 $y_j$。每个早期点加强了 $h\Delta_j$，求和后与 (3) 相减恰得 $C-B\ge hk\Delta_j-\epsilon$。

每个计划都落入上述某一情形，故局部线性表达式与零的最小值为共同下界。该推导无需知道哪个 $j$ 对最优计划取到最大右偏移。

## 4. 匹配的上界

零增量有基准计划。对任意 $j\ge1$，令 $k=i_j$，把切分点移到 $x_k$。以 $D_t$ 表示第 $t$ 期需求。定义
\[
 d'_v=\mathbf1_{u_v\ge x_k},\quad
 e_v=b_v+d'_{v+1}-d'_v,\quad
 M_v=\max_{w\ge v}(d'_w-u_w),\quad
 s_v=u_v-d'_v+M_v .
\]
正偏移到零偏移的边上 $e_v=1-d'_v$，反向边上 $e_v=d'_{v+1}$，均为二元。由后缀最大值递推可得
\[
 s_E=0,\qquad
 s_v=\max(0,\ s_{v+1}+D_{v+1}-(1-e_v)).
\]
故实际后续生产为 $\min(1-e_v,s_{v+1}+D_{v+1})$，恰在 $e_v=0$ 时严格为正，因为每期需求为正。任意 $v$ 的 $0\le M_v\le1-x_k$，由定义得 $s_v\ge0$，再以 $u_v<x_k$ 或 $u_v\ge x_k$ 分情况得 $s_v<1$。

对于 $i\le k$，后缀内有 $L_k$，所以 $M_{L_i}=1-x_k$。对于 $i>k$，后缀内的正指示点偏移均至少 $y_j$，且右侧 $R_j$ 取到 $y_j$，故 $M_{L_i}=1-y_j$。首期期末库存若 $x_1\ge x_k$，则 $s_1=x_1-x_k\le1-3\sigma$。若 $x_1<x_k$，则 $x_k-x_1\ge3\sigma-\epsilon$，有 $s_1=1-x_k+x_1\le1-\sigma$。因此首产 $\sigma+s_1$ 合法。

$z_v=d'_v-d'_1$，总系数为零，故 (1) 的开机费部分可直接用 $d'$ 计算。左右端中各有 $m-j+1$ 个正指示，右侧总权重为 $W_j=m-P_j$。总费用增量为
\[
 (m-j+1)-W_j+h\{m(1-y_j)+k\Delta_j-(m-j+1)\}
   = hk\Delta_j-\epsilon .
\]
因此每一个线性候选值都可实现。取其中与零的最小值即证第 1 节公式，并且实现计划的库存均至多为 1。

## 5. 返回实数终值下界

* 最前补 $r$ 期时，每期需求 $1-\sigma/4$，开机费、单位生产费均为 1。任一前缀 $t\le r$ 的总需求大于 $t-1$，故前 $t$ 期均须开机。进入主段的库存至多 $r\sigma/4<\sigma$，主段首期必开。补期允许携带库存不影响 (1) 和 (2)，构造计划补期按需生产即可。
* 令 $n=4m+r$，所有 $n$ 期持有费加 $\rho=\epsilon/(8n)>0$。任何计划成本只增，而第 4 节构造的未扰动最优计划全程库存不超过 1。故闭盒上 $V_0(x)\le V(x)\le V_0(x)+\epsilon/8$。尤其中心 $V\ge B$，上侧面 $V\le B-7\epsilon/8$。**第 1 节的等式没有声称覆盖扰动后的精确终值。**
* 考察实输入外框 $[3\sigma,4m\sigma+\epsilon]^m$。其上所有需求均严格位于 $(0,1)$，且基准计划合法。判定时外框外直接拒绝，框内要求 $|\sum x_i-m/2|<\sigma/4$ 以及 $V(x)>B(x)-\epsilon/2$。中心均接受。上侧面被费用判定排除，下侧面有 $\sum x_i-m/2\le-\sigma+(m-1)\epsilon<-\sigma/2$，也被排除。任意两个排列盒闭包不交，间距至少 $3\sigma-\epsilon$。每个开盒与接受集之交非空，且在接受集中既开又闭。故接受集至少有 $m!$ 个连通分支。如此只需单次终值调用，不依赖盒内其余点是否接受，也无需在归约时求输入排列。
* 采用原归约引述的 [Ben-Or 定理 3](https://ic.unicamp.br/~rezende/ensino/mo619/Ben-Or%2CAlgebraicComputationTrees1983.pdf#page=3)，接受集的分支数给出 $\Omega(\log(m!))-O(m)$ 的代数计算树高度。构造及额外判定只需 $O(m)$ 次算术与比较，故单个终值的最坏代价为 $\Omega(n\log n)$。这里使用原归约的外部计算树定理，未独立形式化该定理。论证不适用于免费取整或能直接按实数字位寻址的模型，也不提供整数需求字 RAM 的同量级下界。
* 令 $K=8m(m+1)$。则 $\epsilon=1/K$，$\sigma=2m/K$。全部费用同乘 $8nK^2$ 后为正整数，量级至多 $O(n^6)$，价格由 $n$ 预先确定。单位生产费也同步放大。实数输入自由度只在需求，判定时构造基准成本使用未加扰动的费用。

## 6. Lean 覆盖与实验

[Pivot.lean](Pivot.lean) 直接使用 Mathlib。有七个入口的 [公理输出](axioms.txt)，均仅依赖 `propext`、`Classical.choice`、`Quot.sound`。索引从零开始，Lean 中 `π i` 表示目标 $i+1$ 对应的从零起算左时间，所以精确式乘数是 `(π i).val + 1`。

| 入口 | 证明内容 |
|---|---|
| `certificate` | 任意整数标签和跨左右的可行性不等式推出式 (5)，含对最大右偏移的选择 |
| `Spacing.tail`、`Spacing.positive_setup` | 显式前缀差分和原尾和的一致性、每个真非空前缀开机费为正 |
| `Path.summation_by_parts`、`Path.monotone_budget` | 从相邻产量上界和库存方程推到费用恒等式与式 (2) |
| `center_cost`、`box_cost` | 对实际参数，未扰动中心费用不低于基准，闭盒费用不低于基准减 $\epsilon$ |
| `precise_certificate`、`tight_box_cost` | 第 3 节强化下界，凡不超过零和全部线性候选的实数都不超过真实增量 |

`Path` 接收主段的库存、需求、产量、偏移、整数标签、停产标记及相邻关系。真实计划取首标签零，相邻作差即可满足。形式化针对开机费和左端持有费的相对增量。补齐段和主段首期开机、单位生产费用相消、显式匹配计划的存在、正扰动与拓扑分离见手工证明。未把它们或外部计算树定理计入 Lean 覆盖。

[check.py](check.py) 用独立逆向库存表核对闭盒公式。末状态所需库存为零。固定开机模式时，每期从后往前求满足后续总量的最低期初库存，开机即尽量在当期生产。任意同模式可行计划的先期库存逐点不低于该构造，持有费非负且生产总量固定，所以该模式只需检查此代表。相同期初库存的状态仅保留费用最小者。程序对零库存起点求精确终值，未调用 WW 求解器。数量和费用独立按分母最小公倍数化为整数。对所有实例分别核对无库存上界和上界 1、添加正扰动前后四种组合。

[计数记录](check.json) 包含 1,626 例与 6,504 次精确求解。$m=1,2,3$ 对全部排列及每坐标六个差值 $0,t_i/3,t_i,4t_i/3,\epsilon,\sigma+\epsilon$ 穷举，$t_i=\epsilon/(hi)$，补齐期数随样例循环，计 1,374 例。另有 252 个随机例，最大 $m=40$。包含 632 个上侧面点、521 个没有碰上侧面但发生严格改进的点、280 个临界等号点，并按第 4 节逐项重放全部 1,626 个最优计划。有限测试不代替证明。

在包根已准备好编译环境后 执行以下命令。`replay.py` 检查两个归档记录，使用已有只读 Mathlib，不生成库对象。只有 Python 的场景可在本目录单独运行 `python3 -B check.py`。

```sh
# 在已准备好 Lean 4.33.1 和 mathlib 的包根执行，设置见 ../../lean/README.md
export LEAN_PATH="${R15_MATHLIB_PATH:-$LEAN_PATH}"
cd independent/unbounded-review
python3 -B replay.py
```

[重放记录](replay.json) 包含 Lean 4.33.1 与 Python 3.14.3 运行结果。两组输出均与归档逐字节匹配，时间只用于记录这套证明和检验的资源消耗。

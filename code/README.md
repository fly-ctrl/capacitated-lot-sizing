# 程序、输入契约与数值审计

从交付包根目录运行。脚本均读取普通文本。建议 Python 3.14，主算法只用标准库。C++ 需支持 128 位整数的 C++20 编译器。以下命令用一个新的临时目录，不覆盖示例。整套示例可改用 `python3 -B reproduce/demo.py`。

~~~sh
work=$(mktemp -d)
c++ -std=c++20 -O3 -Wall -Wextra -Werror code/ww.cpp -o "$work/ww"
c++ -std=c++20 -O3 -Wall -Wextra -Werror code/main.cpp -o "$work/frontier"
c++ -std=c++20 -O3 -Wall -Wextra -Werror code/short.cpp -o "$work/short"
~~~

## 1　完整 WW 批量生产

[整数示例](../examples/ww.in) · [解](../examples/ww.sol) · [有理示例](../examples/rational.in) · [解](../examples/rational.sol)

~~~sh
"$work/ww" < examples/ww.in > "$work/ww.sol"
"$work/ww" --narrow < examples/ww.in
python3 -B code/planww.py examples/ww.in "$work/ww.sol"
python3 -B code/planww.py < examples/rational.in > "$work/rational.sol"
python3 -B code/planww.py examples/rational.in "$work/rational.sol" --method vertices
~~~

第一行是 `n q`。随后每期六列依次为 `D H f p h m`，即需求、期末仓容、每批收费、单位产价、单位库存费、允许批数。初末空仓，生产量上界 $mq$，正产量 $u$ 付 $f\lceil u/q\rceil$，另付线性费用。输入条件为 $q>0$，$D,H,f\ge0$，$m$ 是非负整数，$p_i+h_i\ge p_{i+1}$。无仓容限制可填累计最大产能上界。`n=0` 合法。每个实例固定输出三行。

1. 最长可行前缀长度 $k$。若 $k<n$，第 $k+1$ 期是首次不可行。
2. 前 $k$ 个前缀各自末库存为零时的最优费用。
3. 长度 $k$ 的一份实际生产量序列，按期正序排列。

七期例的费用为 $5,45,45,54,84,95,105$，生产量 $3,5,2,0,9,8,0$，逐期库存 $2,0,2,0,0,3,0$。有理例末值为 $326243/27720$。金额是精确数。每种求解器都支持平局，最优计划可能不唯一。

- [ww.cpp](ww.cpp) 默认调 [mixedww::solve](ww.hpp)。`--narrow` 调用 [narrowww::solve](narrow.hpp)，额外要求所有期末上界的最大值严格小于 $q$，包括输入末行。只需要期际上界时，可把已知全长实例的最后一行仓容设为零，不影响任一前缀空仓最优值。`--batch` 接受连续多个实例，每个实例各三行输出。
- 另有 `ww --intervals` 使用 [intervalww::solve](intervals.hpp)。按价格和期号预排序，树状数组做带计数的两侧裁剪。适用于一般仓容与多批，整数除法，最坏 $O(n^2\log(2+n))$ 次运算、线性记录，用于中小规模的独立对照。与 `--narrow` 互斥。见[另一路推导](../review/regeneration.md)。
- C++ 逐行接口是 `Mixed::append` 和 `Narrow::append`，在计算前逐行检查范围、累计产能和 WW 条件。首次返回假时停止。`finish()` 回溯并移出值数组，调用一次。整表入口先验证全输入，故命令行不是常驻在线服务。
- `Narrow::priced(row, cost)` 可按期接收一个确定性、无副作用、返回精确整数总价 $P(j)$ 的函数，替换该行批费。要求 $P(0)=0$，非降，所有相邻增量均为 $[0,10^9]$ 中的整数，建议函数返回 `mixedww::W`。需能无损转为有符号 128 位整数，函数自身的算术也必须精确。已检查所查询的总价及相邻差。本接口最多查三处，无法验证未查询的全表单调性。调用者仍需满足其余行契约。例见 [checkprices.cpp](checkprices.cpp)。此推广不在默认三行 CLI 中。
- [planww.py](planww.py) 从标准输入求解时调用[独立动态图实现](../independent/mixed/mixed.py)，用 `Fraction`，可输入整数、十进制字符串或 `a/b`，$p,h$ 可带符号。给两个文件时验证首个不可行处、账单、生产、每个前缀最优值。默认 `permissions` 枚举许可，固定许可从末端反推必要库存。`vertices` 用[原始累计生产多面体](../independent/mixed/oracle.py)的候选顶点。`intervals` 用[再生区间和带计数的 AVL](../review/regeneration.md)，多批也无须展开每一批。前三种独立于阈值算法，枚举法只适合小例，有可调的 `--limit` 保护。`stream` 重算快速有理解。完整 WW 的验算需另行优化，未声称有线性独立最优性证书。

## 2　等额支出、时钟和有序时间窗

~~~sh
"$work/frontier" --direct < examples/signed.in > "$work/out"
python3 -B code/proofcheck.py examples/signed.in "$work/out"
python3 -B code/exact.py < examples/signed.in
~~~

[输入](../examples/signed.in) · [C++ 解](../examples/signed-cpp.sol) · [独立列表解](../examples/signed.sol)

|首行|后续每行|约束|
|---|---|---|
|`stock n q I`|`C a w`|初值 $I\ge0$。先加带符号净补给 $a$，截到容量 $C\ge0$，再选是否支付 $q$。跳过也须非负|
|`clock n q`|`r d w`|释放非降，截止可降，每步均需满足 $T_i=\max(T_{i-1},r_i)+qx_i\le d_i$，初钟可取 $r_1$|
|`jobs n q`|`r d w`|释放与截止分别非降，$r_i\le d_i$。时长 $q$ 的工作可跳过，接触允许|

输出首行是 `k value t`。接着是 $k$ 个前缀最优值、$k$ 个末计划决策位各一行，最后 $t$ 行各含 `a c z`，代表闭区间 $[a,c]$ 的正价格 $z$，下标从 0 开始。$k$ 为最长可行前缀。`jobs` 实际最早开工时间为每个入选作业的 $\max(T_{i-1},r_i)$。例中 $k=9$，价值 41，8 项证书，实际前缀 $7,12,16,24,8,20,28,28,41$。

- [main.cpp](main.cpp) 默认先排序压缩释放余数，`--direct` 直接按整数余数键，`--batch` 多实例。两者均生成证书。负收益保留约束，决策跳过。
- [exact.py](exact.py) 为有理数独立列表基准。另有[按比较维护全局树的实现](../independent/structure/README.md)，可直接调用，接口契约见该说明。
- [proofcheck.py](proofcheck.py) 无优化调用，逐项重放原始余额或时钟，检验实收和末值、每个正价区间的紧性与覆盖。时间为 $O(n+t)$ 次精确算术，算法生成 $t\le2n$。任意外来证书的长度单独计入。它不逐项证明外部提供的早期前缀最优值。

## 3　纯开机和短重叠

~~~sh
python3 -B code/lots.py < examples/lots.in > "$work/lots.json"
python3 -B code/checklots.py examples/lots.in "$work/lots.json"
printf 'lots 3 5 4\n1 4 3\n2 4 9\n1 0 2\n' | "$work/short"
~~~

- [lots.py](lots.py) 读 `n q`，每期 `D H f`，实物量允许有理数。每期开机一次，产量不超 $q$，只有开机费。[实例](../examples/lots.in)与[JSON 解](../examples/lots.json)含 7 期，最优开机费 22。[checklots.py](checklots.py) 核验末计划和区间下界，前缀证书范围同上。
- [short.cpp](short.cpp) 读 `lots n q H` 后每期 `D H_i f`，或 `clock n q H` 后每期 `r d w`。均要求整数且 $0\le H<q$，前者要求 $0\le H_i\le H$，后者要求 $r_i\ge\max(r_{i-1},d_{i-1}-H)$。输出 $k$、前缀值、生产量或决策位三行，不返回覆盖。支持 `--batch`。狭窄仓储的完整 WW 算法应使用 `ww --narrow`。
- [prefixcheck.py](prefixcheck.py) 接受时钟、余额、作业或纯开机的实例与解文件。先验末计划证书，再独立重算所有前缀。时钟类直接合并“完成时间、已得收益”的不被支配状态，跳过和接受各生成一条有序流。较早且收益不低的状态可代替较晚状态。任一最早完成时间为某次释放加至多 $n$ 个 $q$，故最坏 $O(n^3)$ 次算术、$O(n^2)$ 记录。纯开机采用独立的再生区间算法。全前缀复核另计成本。
- 多机算法的[输入输出和外部流接口](../independent/machines/README.md)另列。多机 JSON 对作业和机器用 1 起始编号。


## 4　数值与空间审计

### 4.1　WW 整数程序

[validate](ww.hpp) 规定 $n\le10^6$，$q,p_i,h_i,f_i,m_i$ 均在 $[0,10^9]$，$q>0$，$D_i,H_i\in[0,10^{15}]$，$q\sum m_i\le10^{15}$，且 $S=\sum_{i<n}(p_i+h_i-p_{i+1})\le10^9$。输入超界直接拒绝。数学定理可允许更大数值和带符号的线性费用。独立有理实现没有上述机器界。

1. 可行前缀的需求和、绝对右端不超累计可生产量。判定首次失败所用算式在 $3\cdot10^{15}$ 的数量级内。折回后尚未截断的点小于新原点加 $q$，其他点不超累计产能。行号、整行位移和回溯库存均可用有符号 64 位。
2. 整数输入下，所有行在一个固定余数右侧的密度和最多为 $S$。供给操作和折回只是移动，仓储截断只减少，单次线性注入只覆盖每个余数至多一次。一个有理余数写成 $v/a$，可取 $1\le a\le10^9$，$0\le v\le q a\le10^{18}$。位置与平移存 64 位，小仓库的同一标记累计平移是两个 $[0,q]$ 内位置之差。跨链平移差至多 $2q$。窄库恢复只在整数上比较阈值，可存其下整。
3. 两个不同的余数距离不小于 $10^{-18}$，故 `floor(2^60 v/a)` 严格保序。把 $v$ 先转为无符号 128 位再左移，乘积小于 $2^{120}$，商小于 $2^{90}$。同位事件在 [meld](ww.hpp) 内直接合并，封口时在右片临时置入的负修正会先抵消旧原子，合并完毕才可搜索。每个有效原子非负。
4. 总质量不超 $\sum f_i+qS\le 10^{15}+10^{18}$。每个跳变系数绝对值不超 $10^9$，截距含原子及至多 $qS$ 的位置乘积。通用实现注入至多 4 个原始标记，每步按费切分或补缺至多 2 个，最终裁剪至多 2 个。完整旧行折回前，行数每步净新增至多 6 个，新落点只有两行。折回每个完整行及至多一个边界行各造至多 2 个标记，故累计用 $32n$ 个原始标记足够。窄库每步至多 4 个标记，截断时的高度差来自单个边际收费。即使用保守的 $10^8$ 个标记与每个 $4\cdot10^{18}$ 的绝对截距界，累计截距乘局部分母、再加斜率项也小于 $10^{37}$。计费折回乘数不超 $10^{15}+1$，任一折回总量乘质量小于 $3\cdot10^{33}$。非负实际账单不超 $10^9(\sum m_i+\sum u_i+\sum s_i)\le 2\cdot10^{30}$。这些量都在有符号 128 位范围内。这里给出源码级界和运行检查，未形式化编译器。
5. 数学比较树实现来自[混合树](../independent/mixed/README.md)，旋转和归并按虚节点势计费。C++ 使用固定位宽压缩二进制树，不能把常数高度的机器假设当作任意实数键算法。若把位宽另记为 $w$，内部路径部分可按总 $O(nw)$ 计，外侧 AVL 仍有 $O(n\log(2+n))$ 项。独立有理代码计算成本还取决于整数运算、化简和商。

### 4.2　时钟程序

[io.hpp](io.hpp) 与 [short.cpp](short.cpp) 的各数值输入绝对值至多 $10^{12}$，$0\le n\le 2\cdot10^6$，$q>0$，余额初值与容量非负。事件顺序和时钟域另按上述契约。公开 CLI 在读入处检查边界。`Frontier::append` 与 `Solver::add` 接收换算后的时钟事件，另检查 $|r|,|d|\le 2{,}000{,}001 \cdot10^{12}$、收益及事件数。

输入收益正部之和不超 $2\cdot10^{18}$。每份标签质量来自某期的新生量，至多为当期收益，分裂保持和。总奖励、任一覆盖前缀及差分数组的正负部分都在这个范围内。时钟折回的总扣款不超历次提升的总奖励，因为每次扣减对应此前尚未抵销的提升，故单个非负乘积也不会超界。绝对累计流入小于 $2.001\cdot10^{18}$，有效坐标从出生释放起最多上移 $nq$，因此绝对值小于 $4.002\cdot10^{18}$。用行号乘 $q$ 时还可能对齐到相邻行，差值仍在 64 位范围内。短窗库的收费和移动同理。`--direct` 的余数不足 40 位，附加 21 位唯一编号仍可放入无符号 64 位。选用有符号前缀和负时刻时，`divmod` 把 C++ 的向零商修正为欧氏商。

内存池按需求增长，空槽复用。回溯只依赖每期保存的少量标量，故无须保留前面各版本的树。程序保留输入数组和输出，峰值按进程计算，详见[实验报告](../experiments/REPORT.md)。

# 额外开机费的连续判定与整批归约

[Surcharge.lean](Surcharge.lean) 对应 [论文价格边界](../../paper/prices.tex) 和[Lean 逐项对应](../../lean/CORRESPONDENCE.md)。独立命名空间为 **Charge.Surcharge**，只导入 Mathlib。该文件证明了从正整数 SUBSET SUM 到连续生产判定的两个方向，给出双向构造和精确整数库存表。未把已知 NP 完全性定理作为本地前提加入 Lean。

## 1　对象与下标

一般工厂 **Plant N** 有 \(N\) 期，单位批量 \(q=1\)，单位生产和单位持有费均为 1。期限内产量为实数 \(u_i\)，库存为实数 \(s_k\)。第 \(i\) 期把状态从 \(s_i\) 变为 \(s_{i+1}\)，下标 \(i\) 从 0 开始。有效库存状态包括 0 和 \(N\)。**Feasible** 明确检验

\[
 s_0=s_N=0,\qquad 0\le u_i\le m_i,\qquad
 s_i+u_i=D_i+s_{i+1},\qquad s_k\ge0 .
\]

**Plant.bill** 使用实际的 \(j_i=\lceil u_i\rceil\)，费用为
\[
 \sum_i u_i+\sum_i(c_i j_i+F{\bf1}_{j_i>0})+\sum_i s_{i+1}.
\]
**paid_active** 证明 \(j_i>0\) 当且仅当 \(u_i>0\)。库存函数在时域外的取值不进入判定。**Accepts** 的量词直接遍历实产量与实库存。**AcceptsBounded** 另加仓储上界。**unrestricted_eq_bounded** 由守恒证明总需求和 \(Q\) 可作统一上界。

**Source n** 含 \(n+1\) 个正整数物品、正目标 \(T\le\sum a_i\) 和整数 \(\lambda\ge2\)，归约后有 \(N=n+2\) 期。多加一位只是为了用非空类型定义首项。按非增顺序排列物品后，

\[
 A=\max(n+1,a_0),\quad Q=A+T,\quad
 L=(n+3)Q,\quad F=A(L+1),\quad C=\lambda F .
\]
首期产能为 \(A\)，随后为各物品的值。前 \(n+1\) 期需求均为 1，末期需求为 \(Q-(n+1)\)。批费为 \(c_i=C-\lfloor F/m_i\rfloor\)，预算为 \(B=(C+1)Q+L\)。物品按位置索引，即使两个值相等，也有两个可区分的选择位置。

## 2　可复查的结论

|Lean 名称|实际命题|
|---|---|
|**reduction**|同时证明正需求、正公共开机费、正且非增的产能和批费、实数比例 \(F/c_i\le1/(\lambda-1)\)，以及无界和上界为 \(Q\) 的两种判定等价。|
|**arbitrary_input**|由任意非空正整数输入得到符合限制的排序实例，并保留 SUBSET SUM 的真假。排列存在性用有限交换论证，重排子集使用位置双射。|
|**Source.marginal_drop**|报价首个增量为 \(c_i+F\)，后续均为 \(c_i\)。实际可用的增量只取到第 \(m_i\) 项。|
|**Source.bill_identity**、**Source.exact_counts**|费用精确分解为 \(Q+CJ+R+\sum_i s_{i+1}\)。若达预算，则 \(J=\sum_i j_i=Q\)，且 \(R\le L\)。|
|**Source.no_fractional_output**、**Source.bill_iff**|已知 \(J=Q\)，由于 \(u_i\le j_i\) 且总和相同，各期必有 \(u_i=j_i\)。对每个可行计划，达预算当且仅当逐期产量为零或等于该期产能。|
|**Source.subset_iff**、**Source.subset_iff_bounded**|存在恰好达到目标的子集，当且仅当存在账单不超过预算的实数生产计划。|
|**Source.productionEquiv**、**Source.decode_stock**|目标子集与达预算的生产向量构成双射。生产向量又唯一确定有效时域内的全部库存值。这里的对象是达预算的向量，不限于全局最优向量。|
|**Source.always_feasible**、**Source.value_reduction**|即使无目标子集，构造的工厂仍物理可行。实数最小值可由整数生产和库存达到，否定实例的最小费用至少为 \(B+1\)。|
|**Source.binary_bound**|若 \(n+4,a_0,T,\lambda\le2^b\)，则 \(Q\)、各需求和产能至多 \(2^{b+2}\)，\(F\) 至多 \(2^{3(b+2)}\)，批费至多 \(2^{4(b+2)}\)，预算至多 \(2^{5(b+2)}\)。|

关键的逐期费用恒等式对所有合法整数权限 \(0\le j\le m_i\) 成立。若 \(j>0\)，超出公共基价 \(Cj\) 的部分为
\[
 F-\lfloor F/m_i\rfloor j .
\]
满产时这是 \(F\bmod m_i<m_i\)。若 \(0<j<m_i\)，该项至少为 \(\lfloor F/m_i\rfloor\ge L+1\)。每次使用自然数截断减法前，证明都保证了所需的非负性。首期需求为正使首期必须开工，因而从任意达预算计划去除首期后，正产量位置的总和必须为 \(T\)。

## 3　连续产量的整数证书

**Feasible.integer_witness** 在任何上述一般工厂上将整条实库存序列替换为 \(b_i=\lfloor s_i\rfloor\)，再取 \(a_i=D_i+b_{i+1}-b_i\)。原平衡式给出
\[
 b_i\le D_i+b_{i+1}\le b_i+\lceil u_i\rceil .
\]
因此 \(0\le a_i\le j_i\)，实际批费和库存费都不会增加，生产总量保持不变。这一步使用单位批量、整数需求和恒定单位生产费。它是独立于论文倒推最低库存的另一条整数化证明。

**Certificate.verify** 只接受两组有限自然数数组，分别以 **Fin N** 和 **Fin (N+1)** 为索引。验证器检查生产上界、库存上界、库存守恒、空端点和整数账单。**Certificate.verify_iff** 与 **Source.certificate_iff** 给出它和连续判定、目标子集之间的等价。**integer_minimum** 将任一物理可行实例的实数优化归结为非空自然数集的最小元。

## 4　库存表的证明边界

表中每行是长度 \(Q+1\) 的向量。**Table.rows** 由上一行生成下一行。给定相邻库存 \(x,y\)，只有 \(z=D_i+y-x\) 可能满足守恒。若 \(0\le z\le m_i\)，新增 \(z+P_i(z)+y\)。其余候选无效。对预算 \(B\)，超过预算和不可达都存为 \(B+1\)。所有费用非负，故截断安全。

* **Table.rows_iff** 对每个前缀、每种期末库存和所有 \(t\le B\) 证明表项至多 \(t\) 恰当于存在相应的部分整数计划。
* **Table.test_iff** 与 **Table.test_bounded_iff** 证明可执行布尔判定和两种连续计划判定等价。
* **Table.optimum** 在工厂可行时，用合法计划账单的统一上界作截断预算，证明 **Table.result** 是由整数计划达到的实数全局最小值。
* **Source.table_iff** 与 **Source.result_iff** 将这两个程序直接连到原子集判定。
* **Table.transition_count** 形式化稠密候选三元组的个数 \(N(Q+1)^2\)。这是索引集合的基数。求解程序的算术复杂度还使用逐行存储、每对库存常数次算术和每行取最小值的通常实现分析。Lean 未核算编译器执行步数、实际存储分配、编码器、排序算法时间或图灵机成本。

已知的正整数 SUBSET SUM 的 NP 完全性、排序和整数运算的标准位复杂度及最终的弱 NP 完全性分类保留在[论文](../../paper/prices.tex)的纸面论证中。本文件不为固定乘数上界、固定仓储比或任意计费方式给出额外困难性结论。

## 5　重放

使用本轮指定的 Lean 4.33.1 及固定版本 Mathlib。在本轮根目录并已设置好 Mathlib 的 LEAN_PATH 时运行下列命令。无需本项目其他 Lean 模块。

~~~sh
lean -j2 -DautoImplicit=false -DwarningAsError=true independent/pricing/Surcharge.lean
~~~

单文件有 95 个显式命名的定理命令，另有定义、等价结构和自动生成的声明。以源码输入进行的本地全声明依赖检查只出现 **propext**、**Classical.choice** 和 **Quot.sound**。自动生成的定理和声明应按交付包的模块审计单独计数。

以下检查不写临时源文件。物品为 3 和 2，目标分别为 2 和 1，\(\lambda=1001\)。

~~~sh
{
  cat independent/pricing/Surcharge.lean
  cat <<'END_TEST'
open Charge.Surcharge
def sample : Source 1 where
  a i := 3 - i.val
  pos i := by omega
  sorted _ _ h := Nat.sub_le_sub_left h 3
  T := 2
  target_pos := by decide
  target_le := by decide
  lam := 1001
  lam_ge := by decide
def mismatch : Source 1 := { sample with T := 1, target_pos := by decide, target_le := by decide }
#eval (Table.test sample.plant sample.budget,Table.result sample.plant,sample.budget)
#eval (Table.test mismatch.plant mismatch.budget,Table.result mismatch.plant,mismatch.budget)
#eval Certificate.verify sample.plant sample.budget ![3,0,2] ![0,2,1,0]
END_TEST
} | lean -j2 -DautoImplicit=false -DwarningAsError=true --stdin
~~~

本地结果依次为判定、连续最小费用和归约预算两组三元组，以及第一个实例的显式整数证书检验结果。

~~~text
(true, 315324, 315340)
(false, 204227, 204224)
true
~~~

纸面归约另有[独立 Python 小例穷举](../../code/hardness.py)。这些算例用于复查实现，不替代全称命题的证明。

# 恒定批量下的生产计划与库存上界

**AI-authored by OpenAI Codex**  
**Pengfei Lian (fly-ctrl)**  
Project Organizer and Repository Maintainer

[英文论文](output/pdf/lot-sizing.pdf) · [英文首页](README.md) · [代码与输入范围](code/README.md) · [复现步骤](REPRODUCING.md) · [Lean 中文说明](lean/README.md) · [实验方法](experiments/REPORT.md)

## 最快读法

先看第一张图。一种产品，最初库存为零。第一期可以便宜地生产，第二期起跨期持有收费，第三期要交 5 单位，每批最多 4 单位。第三期单独生产不够，因此最优计划先备 1 单位，最后再生产 4。三个独立截止点的最低费用依次为 $0,0,11/2$。同一个末计划提前截断可能比对应前缀的最优解更贵。

在仓库根目录运行以下命令，只用 Python 标准库。第二行用独立顶点法核对每个前缀和末计划。

~~~sh
python3 -B code/planww.py < examples/figure.in
python3 -B code/planww.py examples/figure.in examples/figure.sol --method vertices
~~~

输入首行是期数和批量 $n,q$。每期六项是需求、期末仓容、每批费用、生产单价、库存单价、最多批数。输出三行，分别是最长可行前缀长度、各可行前缀的独立空仓最优值和最长可行前缀的一份实际产量向量。[示例文件](examples/figure.in)含分数，须用有理求解器。整数接口可执行以下命令。

~~~sh
work=$(mktemp -d)
c++ -O3 -std=c++20 code/ww.cpp -o "$work/ww"
"$work/ww" < examples/ww.in > "$work/plan"
python3 -B code/planww.py examples/ww.in "$work/plan" --method intervals
python3 -B reproduce/verify.py
~~~

## 主结论

适用单品、无积压、无弃货、初末空仓、允许不足一批生产的模型。每期生产量为 $u_i$，实际付批费 $f_i\lceil u_i/q\rceil$。要求 $f_i\ge0$ 与 $p_i+h_i\ge p_{i+1}$。开机费可以任意起伏。若每期只许一批，这正是恒定产能的固定开机费情形。

- **一般仓容。** 每期至多一批时，最坏时间 $\Theta(n\log(2+n))$，同时只用 $O(n)$ 条记录，含末计划恢复。仓容可随期变化，也可不设。单个末值也有同阶下界。
- **严格小仓。** 已知每期仓容不超过 $H<q$ 时，最坏时间为 $\Theta(n\log(2+\min\{n,H/(q-H)\}))$。固定比例低于一批可达线性。若仅差 $q/n$，仍可能需要对数因子。任意非降的总批价表每期最多访问三项。
- **每期至多 $M\ge1$ 批。** 逐批同价时，把 $n\log(1+M)$ 加到相应时间界内。若取整是单位代价指令，上界中这项可消去。拓扑下界针对实数代数计算树，不能自动套给带免费取整的机器或字长 RAM。
- **单加开机费。** 一般仓容下，在论文第 6 节的具体限制内可得到弱 NP 完全性。这里允许批数上限变化。不能据此断言恒定单批问题困难。

[2010 报告第 28 页](https://repub.eur.nl/pub/18591/EI2010-17.pdf#page=28)与[2015 论文表 1 和第 5 节](https://doi.org/10.1007/s10479-015-1816-6)有重合的研究目标。本文肯定回答其中的恒产能、无积压、Wagner–Whitin 分支，只算一项。[Van Vyve 2007](https://doi.org/10.1287/moor.1070.0257) 的命题 3.4 要求离散满批，允许欠满的基准在命题 3.6。详见[归属与限制](review/ORIGINS.md)。

## 论文阅读路线

| 位置 | 关键问题 |
|---|---|
| [第 2 节](paper/measure.tex) | 归一化成本的批距差如何成为半开累计量。切点平局为何向右找，末计划怎样反推。 |
| [第 3 节](paper/structure.tex) | 为何点质量非负而斜率修正可带符号。如何给交错归并、旋转和存活副本同时计费。 |
| [第 4 节](paper/narrow.tex) | 仓容缺口如何限制需要有序维护的块数，能永久删除哪些点。 |
| [第 5 节](paper/lower.tex) | 大仓分离、小仓成对排列盒和多批孤立点怎样产生单值下界。 |
| [第 6 节](paper/prices.tex) 与 [第 7 节](paper/clock.tex) | 总批价、另加开机费、带权时钟、计划和末值证书的条件。 |
| [第 8 节](paper/extensions.tex) | 无测度的再生区间算法、累计生产窗口及须有独立订货上限的反向折扣变换。 |
| [第 9 节](paper/evaluation.tex) | 独立对照、实测协议及形式化范围。 |
| [附录 A](paper/comparison.tex) | 整批转移、满批子问题与高价替代来源的归约边界，另附[反例和枚举](review/alternative.py)。 |

## 验收边界

[Lean 对照表](lean/CORRESPONDENCE.md)把 102 组陈述定位到 307 个具名声明。含实数原始账单、三种仓限口径、有限列表逐批与按行直接折回、报价因果性、恢复、状态长度和若干下界构造。快速树的完整程序等价、联合渐近界、外部复杂度定理和 C++ 执行仍在内核证明范围之外。交付的 [54 阶段检查](evidence/checks/checks.json)包含小例、异常输入、大数、独立实现和选定的地址与未定义行为检查。具体编译与工具要求见[复现说明](REPRODUCING.md)。

在时钟与纯开机模型，短证书只保证对应终值。[前缀检查器](code/prefixcheck.py)会另外求解各前缀。完整 WW 模型用 [planww.py](code/planww.py) 与独立算法核对，未声称线性验最优。

[实验](experiments/RESULTS.md)全部使用生成数据。某组对抗时钟得到约 68 倍的耗时比，比较两端输出还不同。其他分布下列表、网格或再生算法都可能更快。没有实厂吞吐、节约费用或跨平台收益承诺。

本版本的研究、数学推导、形式化、代码、实验、审查与写作由 OpenAI Codex 自主完成。Pengfei Lian 负责项目组织和仓库维护，不据此主张人工数学贡献或独立同行评审。本预印本未经独立人类同行评审。原创代码及 Lean 采用 MIT，论文、原创图表与文档采用 CC BY 4.0，原创实例与适用的自生成数据采用 CC0 1.0。仅限有权授予的范围。见[许可与第三方例外](LICENSE.md)、[引用](CITATION.bib)和[贡献说明](NOTICE.md)。

[附录 A](paper/comparison.tex)区分了相邻模型。双生产模式及外包文献的部分特例只能核到公开摘要，保留优先权风险，不宣称全球首次。

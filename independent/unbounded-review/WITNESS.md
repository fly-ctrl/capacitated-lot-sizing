# 补证闭盒最优值与连通分支数

[Witness.lean](Witness.lean) 导入原 [Pivot.lean](Pivot.lean)，补齐 [论文无库存上界归约](../../paper/lower.tex) 的匹配计划和扰动后分离证明。原 `README.md` 与旧重放记录描述的是补证前的范围，均保持原样。

记号取 $m=d\ge1$、$0\le r\le3$、$q=1$。Lean 的目标编号和左时间均从零开始，论文的 $i_j$ 对应 `(π j).val + 1`。右索引零仍为末端 $E$。`Schedule` 记录补齐段与主段各库存，`padQ`、`firstQ`、`edgeQ` 由库存平衡唯一确定实际生产量。`Feasible` 要求初末库存为零、库存非负且所有产量在 $[0,1]$。`cost` 按产量、正产开机和左端持有费逐项计费。补齐段可向主段携带库存。

| `Charge.Unbounded.Witness` 中的入口 | 结论 |
|---|---|
| `Frame.edge`、`Frame.baseline` | 外框上后续需求在 $(0,1)$，各边开机费严格正，基准可行且每期库存小于 1 |
| `Schedule.Feasible.cost_diff`、`cost_lower` | 证明补齐段和主段首期必开、总产量固定。用实际停产指示构造标签，用原模块的 `Charge.Unbounded.tight_box_cost` 证明任意计划的费用下界 |
| `reverse_stock`、`plan_feasible`、`plan_small` | 显式后缀最大值与反向库存递推，停产标记二元，产量严格为正当且仅当开机。验证首产、末库存和全段库存上界 |
| `M_before`、`M_after`、`plan_cost` | 切点 $x_{i_j}$，对应左右后缀最大值 $1-x_{i_j}$ 与 $1-y_j$。求和证明每个候选的相对费用恰为 $(1+\epsilon)i_j(y_j-x_{i_j})-\epsilon$ |
| `exact_box`、`box_value` | 未扰动最优值等于基准加零和全部线性候选的最小值。实现计划的各期库存小于 1，且击败或追平全部无上界计划 |
| `minimum_attained`、`exact_on_frame` | 同一开机模式内取库存坐标下确界，保持差分约束，开机费只会弱减。有限个模式足以证明非负扰动后的最小值可取，不将此枚举作为快速算法 |
| `perturbation`、`point_accepted`、`no_boundary` | 全部期末另加正费 $\rho=\epsilon/(8(4m+r))$，闭盒内 $V_0\le V\le V_0+\epsilon/8$。判定接受每个排列中心并排除盒面 |
| `factorial_components`、`terminal_separation` | 对只要求在外框上返回精确最小值的单个终值函数，构造 $m!$ 个不同的非空连通分支。未声称该族穷尽接受集 |

`unlimited`、`downward_unlimited` 和 `limits_allow`、`downward_limits` 分别覆盖无上界与任意逐期上界至少 1 的情形。Lean 证明止于分支计数。Ben-Or 外部定理、构造的运行时间、价格尺度换算及求解器程序不在此文件的形式化范围内。

本地检查使用 Lean 4.33.1、只读 Mathlib、`-j2 -DwarningAsError=true -DautoImplicit=false` 和 `leanchecker -v Witness`。十二组具名依赖检查与独立模块全声明审计通过。共 326 项声明，其中 247 项为定理型声明，含自动生成的等式等辅助项，依赖限于 `propext`、`Classical.choice` 和 `Quot.sound`。统一复验见 [reproduce/lean.py](../../reproduce/lean.py)。单独复验可在包根的本地环境运行下列命令，输出写入新的临时子目录。

```sh
# 在已准备好 Lean 4.33.1 和 mathlib 的包根执行，设置见 ../../lean/README.md
export LEAN_PATH="${R15_MATHLIB_PATH:-$LEAN_PATH}"
build_dir=$(mktemp -d)
export LEAN_PATH="$build_dir:$LEAN_PATH"
cd independent/unbounded-review
lean -j2 -DwarningAsError=true -DautoImplicit=false -o "$build_dir/Pivot.olean" Pivot.lean
lean -j2 -DwarningAsError=true -DautoImplicit=false -o "$build_dir/Witness.olean" Witness.lean
leanchecker -v Witness
```

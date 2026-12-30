# Which related inventory models are equivalent?

Both conversions below take linear work outside the optimizer. The functions [windows and discount](../code/transforms.py) use exact rational arithmetic. Run `python3 -B code/test_transforms.py --full` from the package root. The [window](../lean/Charge/Envelopes.lean) and [order](../lean/Charge/Discount.lean) lemmas are proved over real-valued paths. Bounds, arithmetic costs and literature comparisons in these notes are paper arguments.

## Cumulative production windows

Let $X_i$ be total production to date and impose $L_i\le X_i\le U_i$. Start with $X_0=0$ and take $B_0=0$, $B_i=\max(B_{i-1},L_i)$. The smallest admissible endpoint under consideration is $B_t$ at horizon $t$. Keep all period production restrictions and batch fees from the paper. Bill stock at $h_i(X_i-R_i)$ for a reference level $R_i$.

Production is nonnegative, so $X_i\ge B_i$. A window with $U_i<B_i$ cannot be met. Put

$$
D_i=B_i-B_{i-1},\qquad H_i=U_i-B_i,\qquad s_i=X_i-B_i .
$$

Now $s_i=s_{i-1}+u_i-D_i$ and $0\le s_i\le H_i$. Conversely a feasible stock path yields $X_i=s_i+B_i$ satisfying the original windows, with exactly the same production. Add $\sum_{i\le t}h_i(B_i-R_i)$ to the transformed bill. The coefficient condition is unchanged. A nonnegative safety-stock floor over cumulative demand is one use. For a fixed higher terminal requirement put that lower bound at the last period and check the upper bound. This changes the terminal question. Earlier prefixes still use their own $B_i$.

If a stock ceiling $b_i$ limits supply immediately before demand, then $s_{i-1}+u_i=D_i+s_i$ converts it to $H_i=b_i-D_i$ if $b_i\ge D_i$, and otherwise the period is impossible. This is independent of the production cap.

An aggregate window does not encode different service priorities or assignments to named customers. A signed linear reference charge is also different from separate tariffs on positive and negative inventory.

## Full-order discounts and slack

Consider one production opportunity per period, $0\le D_i\le q$, no backlog, no disposal and zero endpoints. For a **fixed horizon** $t$ reverse chronology, writing $j=t+1-i$. Set

$$
v_j=q-u_i,\qquad d_j=q-D_i,\qquad b_{j-1}=s_i,\qquad b_j=s_{i-1}.
$$

Thus $b_j=b_{j-1}+v_j-d_j$, $0\le v_j\le q$, and $0\le b_j\le H_{i-1}$ for $i>1$. The endpoints are zero. The same substitution backwards proves bijectivity. Stock $b_{j-1}$ costs $h_i b_{j-1}$, so the reversed ending holding charge is $g_j=h_{i-1}$ for $j<t$. The end rate is immaterial.

Take a constant $K$ and set regular and discounted unit prices

$$
R_j=K-p_i,\qquad r_j=R_j-f_i/q .
$$

Choose $K$ large enough if nonnegative prices are desired. Charge $R_jv$ for $v<q$ and $r_jv$ for $v=q$. In the reversed coordinates, the discount applies to the entire order exactly when the original production is zero. Both cases give the identity

$$
p_i u_i+f_i\mathbf 1_{u_i>0} =
\operatorname{buy}_j(v_j)+p_iq+f_i-K v_j .
$$

The difference in total bills is $\sum_i[p_iq+f_i-K(q-D_i)]$ because the endpoints are zero. Moreover $r_j\le R_j$ and $R_j+g_j-R_{j+1}=p_{i-1}+h_{i-1}-p_i$. Conversely take $K=0$, $p_i=-R_j$, $f_i=q(R_j-r_j)$. Add $q\sum_j r_j$ to the production optimum to recover the order bill. The reversal need not preserve an arrival order or provide all forward order prefixes.

Consequently the capped order variant with $d_j\in[0,q]$, $R_j\ge r_j$ and WW on **regular** prices has the same sharp order for a single horizon as the single-batch model. Both lower-bound families for the warehouse term already have $0<D_i<q$, one allowed batch and constant unit production price. In the linear regime a sum of independent demand charges gives the input lower bound. With a given common ceiling, the interchangeable endpoint constraints at the two zeros preserve that class. The reduction uses only field operations and comparisons and costs $O(n)$. This is a corollary, not another independent lower bound.

### Why a stock cap alone is different

The inventory model in [Papadopoulos, arXiv:2510.11368v4, §3](https://arxiv.org/pdf/2510.11368v4#page=4) limits incoming inventory plus the order. Both tiers are non-increasing. It has no independent upper limit equal to the breakpoint in every period. For a ceiling $B_j$ the condition is equivalent to $b_j\le B_j-d_j$. It implies $v_j\le q$ when $B_j\le q$, but a larger ceiling can allow $v_j>q$.

Take $q=1$, three demands $1/2$, regular price 2, discounted price 1, zero holding and zero endpoints. Provide end-stock room 1 (before-demand ceiling $3/2$). With an independent order cap of 1, the total of $3/2$ permits at most one full order. The best cost is 2, attained by $(1,1/2,0)$. Without that cap, $(3/2,0,0)$ has bill $3/2$, which is optimal by the unit-price lower bound. Reducing all tank ceilings to 1 can delete admissible paths. Append a fourth demand $1/2$. The capped path $(1,1,0,0)$ ends empty but needs pre-demand room $3/2$ in period two.

There is genuine overlap, for example if the stock ceilings already force the order cap, the two price sequences have the required order and terminal conventions agree. With arbitrary nonnegative setup fees, discounted prices can oscillate even when regular prices are constant. Neither the example nor the price test rules out all possible reductions. They prevent identifying the two general results by the direct slack change of variables.

## Executable checks

The [independent grid tests](../code/test_transforms.py) solve tiny cumulative and discounted instances by direct dynamic programs. They rescale quantities and rates to include rational inputs, replay the returned orders and bills, check the strict cap example and reject inputs outside the interface. The use of a grid here is justified for the compared integer-scaled inputs by the integral recovery theorem and the transformations. The tests themselves provide no general complexity proof.

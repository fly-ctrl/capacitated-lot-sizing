# A second solver with no measure or threshold search

The proof below is for the full multi-batch Wagner–Whitin model of the paper. The [reference code](../code/intervals.py) implements it with exact rationals. It serves as a cross-check, including for very large multiplicities. Single-batch regeneration and optimization of full batches by priority are classical. The additional details here give a way to impose both stock inequalities in that approach. No priority claim is made for this alternative algorithm.

## Canonical production and costs

Use boundaries $0,\ldots,n$ and the paper's one-based periods. Fix any empty-ending feasible plan through $t$, put $j_i=\lceil u_i/q\rceil$ and work backwards with

$$
s_{i-1}^*=\max(0,D_i+s_i^*-qj_i),\qquad u_i^*=D_i+s_i^*-s_{i-1}^*,\qquad s_t^*=0.
$$

Induction gives $s_i^*\le s_i$, $u_i^*\in[0,qj_i]$, and $s_0^*=0$. All upper bounds hold. The linear part of the original cost is $\sum p_i D_i + \sum_{i<t}(p_i+h_i-p_{i+1})s_i$. Each coefficient of stock is nonnegative, and batch charges cannot increase either. There are finitely many permission vectors. It follows that an optimum exists among these representatives. Split at all zero stocks. In any resulting segment $[s,t]$, each period strictly after $s$ has a positive predecessor and therefore produces an integer number of full batches (possibly zero). Only the first production may require a partial batch. The search may allow additional internal zero stocks, because any such admissible candidate remains a physical plan.

Set $L_i=\sum_{\ell<i}h_\ell$, $v_i=p_i-L_i$, $c_i=f_i+qv_i$. On an empty-to-empty horizon, summation by parts rewrites total cost as

$$
\sum_i L_i D_i+\sum_i\big(f_i\lceil u_i/q\rceil+v_i u_i\big).
$$

Keep the first term as a prefix constant. Negative adjusted costs cause no difficulty. This identity for complete horizons does not require a nonempty subproblem to have zero incoming stock.

## Counting full batches from the right

Write $R_i=\sum_{\ell\le i}D_\ell$ and $U_i=\min(R_i+H_i,U_{i-1}+m_i q)$ with $R_0=U_0=0$. Stop before the first $R_i>U_i$. At every reachable boundary use the equivalent upper bound $Z_i=U_i-R_i$. An attainable stock never exceeds it. For any complete prefix that passes this test, the whole interval $[0,Z_i]$ is attainable.

Fix a right endpoint $t$. For $i<t$, let $V_i(k)$ be the minimum adjusted cost on periods $i+1,\ldots,t$ using only full batches, $k$ in all, respecting each boundary from $i$ through $t$ and ending empty. Its entering stock equals $R_t-R_i-kq$. Initially $V_t(0)=0$. Missing entries are infinite. To prepend period $i$, minimize

$$
V_{i-1}(k)=\min_{0\le j\le m_i}\{V_i(k-j)+c_i j\}
$$

over integer $j$, then intersect the new count domain with

$$
\left[\left\lceil(R_t-U_{i-1})/q\right\rceil,
      \left\lfloor(R_t-R_{i-1})/q\right\rfloor\right].
$$

The latter step accounts for both bounds on the new incoming stock. No condition on suffix inventories depends on any earlier full-batch assignment once this stock is fixed.

The finite domain is an integer interval $[l,r]$. Its value at $l$ is a fixed cost for $l$ committed batches. Successive increments are sorted costs for $r-l$ optional batches. Each entry has a witness given by the committed batches plus the cheapest $k-l$ options. The invariant is true initially. The recurrence is exactly a sorted merge with $m_i$ identical copies of $c_i$, since a chosen prefix uses an initial part of each list. Ties are broken by period. Raising the lower bound commits the cheapest options and lowering the upper bound discards the dearest. This proves both the invariant and nested witnesses. The commitments only describe one witness family.

## Considering the first period

With suffix $V_s$ available, choose a segment starting at $s$ and ending at $t$. Write $W=R_t-R_{s-1}$, $J=\lceil W/q\rceil$. If the tail has count $k$, first-period production must be $W-kq$. Its batch count is exactly $J-k$, including zero at equality. Intersect $[l,r]$ with $[J-m_s,\lfloor W/q\rfloor]$. Take the minimum of

$$
B_{s-1}+Jf_s+v_s W+V_s(k)-c_s k,
$$

where $B_i$ is the minimum adjusted cost of an empty-ending prefix of length $i$. The minimizing $k$ can be taken to be $l$ plus the number of optional prices strictly below $c_s$, clamped to this intersection. The previous stock at $s$ is zero, and the stock after $s$ is exactly the one required by $V_s(k)$. The least candidate over all starts gives $B_t$. An infeasible start alone is insufficient reason to stop scanning earlier starts. If the full-batch suffix becomes empty, all longer such suffixes are empty. This is a valid stopping condition.

Record one triple $(s,k,W-kq)$ per endpoint. During recovery reconstruct only the chosen disjoint tails, remembering the period of each committed batch and taking prefixes of sorted optional runs. This yields the production plan. Add the prefix constants to the $B_t$ to report the original bills.

## Complexity and test contract

A run is stored once with count, price, period and subtree count and cost. A counted AVL tree supports price ranks, prefix sums and insertion in $O(\log(2+n))$ operations each. A single trim may remove many runs but each run is exhausted once per right endpoint. Each of the two trims per extension can split at most one remaining run. Recovery visits at most a linear number of runs across its disjoint segments in addition to reconstructing the relevant suffixes. Live records occupy $O(n)$ space. The total work is $O(n^2\log(2+n))$ apart from locating the initial grid lines.

Precompute quotients and remainders for $R_i$ and $U_i$ once, even on huge-batch inputs. For $x=aq+r$ and $y=bq+s$ with $0\le r,s<q$, the floor and ceiling of $(x-y)/q$ equal $a-b-[r<s]$ and $a-b+[r>s]$. Thus all pair queries use only comparisons and subtraction. The paper's variation argument bounds the one-time extra cost by $O(n\log(1+\sum m_i/n))$ without floor, or $O(n)$ with floor. The code halves even powers of two exactly. Python integer and rational operations have variable bit costs.

The [test driver](../code/test_intervals.py) compares independently reconstructed bills with the mixed solver on every feasible prefix, and validates each returned plan physically. It also checks vertex enumeration on small instances, both integer solvers where applicable, ties and infeasibility. The exact command for a supplied answer is

~~~sh
python3 -B code/planww.py examples/rational.in examples/rational.sol --method intervals
~~~

The guard on this method bounds the square of the horizon, not the number of batches. The method recomputes optima. Its role differs from the linear certificate checker for scheduling.

## Integer comparator

The separate [C++20 implementation](../code/intervals.hpp) sorts the full-batch prices and period numbers once. An indexed Fenwick tree stores optional counts and signed cost totals in this order. Binary descent finds the price rank of a specified copy and the sum of the required prefix. Only strictly later periods have been inserted, so ties in price lie after the current candidate. Quantities are never expanded into individual copies. Counts are monotone in rank even for negative adjusted costs. The two trims visit at most one partial run each plus the runs exhausted permanently during that suffix scan. Version numbers logically clear the tree without scanning it. Rebuilding disjoint suffixes during recovery uses fewer than $n$ additional extensions. This gives the same time and space orders with integer division. Only the validated input and result types are shared with the mixed optimizer.

The integer contract gives $|v_i|\le 10^9$ since $v_1=p_1$ and each next value subtracts a nonnegative tilt, whose sum is at most $10^9$. Every optional count is at most the total capacity in units, at most $10^{15}$. A signed total of adjusted run costs has magnitude below $2\cdot10^{33}$ even by multiplying these loose bounds. Costs use signed 128-bit arithmetic before multiplication. All grid endpoints used here are integral and bounded by a constant times $10^{15}$. C++ truncates a negative quotient toward zero, so adding one only for strictly positive remainder gives the signed ceiling. Indices and version numbers are at most a small constant times $10^6$.

The comparison command is

~~~sh
work=$(mktemp -d)
c++ -std=c++20 -O3 code/ww.cpp -o "$work/ww-interval-demo"
"$work/ww-interval-demo" --intervals < examples/ww.in
~~~

Use this alternative on moderate horizons. A large multiplicity alone does not require a long scan. A long horizon can require quadratically many candidate segments, including on a machine where the mixed solver is fast.

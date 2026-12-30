# Identical machines with agreeable windows

*Independent technical appendix, 29 December 2026 UTC.* Sections 1 and 2 rederive the earlier results on counts and tight arcs. Sections 3–6 give the new reduction, extraction and structural analysis. The min-cost flow and dynamic tree primitives are external results. [Implementation, verification and limits](README.md) accompany this note.

## 1. Windows and counts

Job \(i=1,\ldots,n\) is optional. Its release \(r_i\) and deadline \(d_i\) satisfy \(r_i\le d_i\), with both sequences nondecreasing. Its processing time is the common \(q>0\). On \(m\ge1\) identical machines a chosen job runs once, without preemption or migration. Jobs may touch at endpoints. We maximize the sum of selected weights \(w_i\). Times can be real. The flow complexity statements require integer weights.

Write \(x_i\) for the selection bit and \(P_i=\sum_{j=1}^i x_j\), with \(P_0=0\). For \(0\le a<b\le n\) put
\[
 B(a,b)=m\left\lfloor(d_b-r_{a+1})/q\right\rfloor,\qquad
 H(a,b)=\min\{b-a,B(a,b)\}.
\]

**Counting lemma.** A selection is feasible exactly when
\[
 P_b-P_a\le B(a,b)\quad (a<b).                                      \tag{1}
\]

Every selected job of the block lies inside the displayed time interval. Each machine can complete at most its length divided by \(q\), rounded down. Conversely distribute selected jobs cyclically in their input order. Every block contributes a contiguous segment of this sequence. Each machine gets at most \(\lceil(P_b-P_a)/m\rceil\) jobs of this block, which is at most \(\lfloor(d_b-r_{a+1})/q\rfloor\). For one machine let \(u_i\) mark its assignments. Start it at \(T_0=r_1\), and set
\[
 T_i=\max(T_{i-1},r_i)+q u_i.
\]
Advancing the clock to \(r_i\) for an unassigned job loses no feasible future execution. Expanding gives \(T_b=\max_{a<b}(r_{a+1}+q\sum_{a<i\le b}u_i)\le d_b\). This also constructs a schedule in \(O(n)\) time by storing only each machine's last true finish. One can cap \(m\) at \(n\) when \(n>0\). The empty instance is trivial.

**Boundary checks.** For \(m=q=2\), three windows \([0,3]\) can accommodate only two jobs. Rounding after multiplying the duration by \(m\) would allow three. Allowing migration with preemption would even change the answer here. In the three unit slots, schedule jobs \(1,2,3\) on one machine and \(2,3,1\) on the other. Dropping agreement also fails. With one machine, \(q=1\) and windows \([0,5],[0,1]\), both jobs can be taken in opposite order while (1) rejects them.

Add the neighboring bounds \(P_i-P_{i-1}\le1,\ P_{i-1}-P_i\le0\). Every inequality now reads \(P_v-P_u\le c_{uv}\), encoded by an arc \(u\to v\) of integer cost \(c_{uv}\). All vertices of this bounded polytope are integral. Otherwise the tight edges, viewed as undirected, either connect every vertex to 0 and force all coordinates integral, or a disconnected component can move slightly both ways, contradicting extremality. Equivalently, rounding every \(P_i\) by \(\lfloor P_i+\theta\rfloor\) for the same \(\theta\in[0,1)\) preserves every inequality. A uniformly random shift preserves expectation.

## 2. Independent audit of the earlier certificate G

Let \(w_0=w_{n+1}=0\) and \(h_i=w_{i+1}-w_i\), \(0\le i\le n\). Thus \(\sum h_i=0\) and \(w\cdot x=-h\cdot P\). A nonnegative flow with net **outflow** \(h\) has cost at least \(-h\cdot P\), by summing the arc inequalities with their flow coefficients. Equality holds precisely when all positive arcs are tight.

Given a feasible selection, retain the tight arcs. Attach source arcs of capacity \(h_i\) for \(h_i>0\) and sink arcs of capacity \(-h_i\) for \(h_i<0\). Internal arcs can have capacity \(M=\sum_{h_i>0} h_i\). A flow of value \(M\) certifies optimality. Otherwise, at maximum flow, the original vertices reachable from the source in the residual graph form a set \(A\) with no tight arc leaving it and \(\sum_{i\in A}h_i>0\). Indeed the cut costs less than \(M\), so it cuts no internal arc, and its capacity is \(M-\sum_{i\in A}h_i\). Decrease \(P\) by one on \(A\), then translate to restore \(P_0=0\). Every possibly tightened inequality had at least one unit slack. The gain is \(\sum_{i\in A}h_i\). This proves both directions without assuming duality.

The tightness of the **uncapped** block arc is equivalent, under (1), to
\[
 P_a\equiv P_b\pmod m,\qquad
 qP_a-mr_{a+1}<qP_b-md_b+mq.                                      \tag{2}
\]
The congruence makes \(k=(P_b-P_a)/m\) integral. Feasibility gives \(k\le(d_b-r_{a+1})/q\), while the strict test says that the latter quotient is less than \(k+1\). Both checks matter. With \(m=q=2\) a single selected job in \([0,2]\) passes the strict test but has slack one. With \(m=q=1\) a skipped job in \([0,1]\) passes a non-strict test but has slack one. In the earlier C++ code the right side is decreased by one before comparing non-strictly. This is valid for its integer input. Its flow routine checks optimal input by assertion, and does not produce the improvement above.

Grouping by \(P\bmod m\), sweeping the keys in (2) in increasing order with queries before insertions at ties, and using versioned Fenwick prefix blocks as in §3 yields a graph of size \(O(n\log(n+1))\). This is the earlier one-maximum-flow certificate method. The theorem's full cost includes that flow call. There is no graph-size-only bound for its solver.

A flaw to avoid in reading such certificates is replacing \(B\) by \(H\) when testing (2). The extra tight constraints from \(b-a\) are already implied by adjacent unit arcs. For a full flow, each positive forward arc \(a\to b\) gives an interval \((a,b]\) of price equal to the flow. The total price covering \(i\), minus the flow on the backward edge \(i\to i-1\), equals \(w_i\) by cutting at \(i\). Each such forward arc has cost \(P_b-P_a=H(a,b)\), whether it is a block or unit arc. Backward arcs have zero cost. Hence the certificate's total cost, obtained by charging each interval its price times \(H(a,b)\), equals the selected weight. Any feasible selection is bounded by this cost, using only coverage and the block bounds.

## 3. One sparse transshipment for optimization

**Theorem.** For arbitrary \(m\), real time coordinates and integers \(0\le w_i\le W\), construct one exact min-cost flow instance with \(O(n\log(n+1))\) vertices and arcs, integer arc costs of magnitude \(O(n^2)\), and demands and capacities of magnitude \(O(n^2(W+1))\). From a minimum-cost flow alone obtain

* a selected subset, its maximum weight and actual execution times,
* an equal-cost cover with at most \(n\) positive integer interval prices,
* for every job, whether it is in all, some but not all, or no optimum,
* the full range of prefix counts over globally optimal schedules, for all prefixes.

Construction needs \(O(n\log(n+1))\) operations. Postprocessing needs \(O(n\log^2(n+1))\) operations with dynamic trees, or \(O(n^2\log(n+1))\) by direct tree paths. The reduction itself uses \(O(n\log(n+1))\) words in addition to the flow solver's own time and space. Real operations on times can be confined to exact additions, subtractions and comparisons. The graph part uses integer arithmetic and indexing. Section 5 specifies the black-box implications. Prefix counts here always refer to optima for the full input. Values of *separately optimized prefixes* are a different output.

### Compressing arbitrary real coordinates

Assume \(1\le m\le n\). Sort the \(2n\) endpoints and translate their minimum to zero. Replace each successive gap \(g\) by \(\min(g,Qq)\), where \(Q=\lceil n/m\rceil\), keeping the correspondence with original endpoints. Any span below \(Qq\) is unchanged. A span initially at least \(Qq\) still has that length or more, since either every gap is unchanged or it contains a clipped gap. Such a span permits at least \(n\) jobs, so the new \(H\)'s equal the old ones. A schedule for any selected set is built on the **original** coordinates.

Each new endpoint is below \(2nQq\). Write the new release of job \(i\) as \(A_i q+\rho_i\) and the new deadline of job \(j\) as \(D_j q+\delta_j\), with both residues in \([0,q)\). Exact division by a real is unnecessary. Build the doubled multiples \(q,2q,4q,\ldots\) until the multiplier reaches \(2nQ\), then greedily subtract them in descending order from each coordinate. Thus the construction uses \(O(n\log(n+1))\) real operations without a floor oracle. The block arc \(i-1\to j\) now costs
\[
 -m A_i + m (D_j-{\bf 1}_{\rho_i>\delta_j}).
\]
Each summand has magnitude \(O(mnQ)=O(n^2)\).

### Two sweeps and their projection

Keep the neighboring arcs. For \(\rho_i\le\delta_j\), sweep the residues upwards, inserting before querying at ties. For \(\rho_i>\delta_j\), sweep downwards, querying before inserting at ties. Use a fresh Fenwick structure for each sweep. Its block ending at \(k\) covers the \(\operatorname{lowbit}(k)\) indices up to \(k\). A point update at \(i\) visits \(k=i\), then repeatedly adds \(\operatorname{lowbit}(k)\) until \(k>n\). A prefix query at \(j\) visits \(k=j\), then repeatedly subtracts \(\operatorname{lowbit}(k)\) until zero. These blocks partition the prefix by deleting successive least significant set bits. The update visits exactly the blocks containing \(i\), since its next index is the endpoint of the smallest larger enclosing block. Each operation visits \(O(\log(n+1))\) blocks.

At each visited update block create a fresh version vertex, add an arc from \(i-1\) of cost \(-mA_i\), and an arc from the previous version, if any, of cost zero. At a query attach each present block version to \(j\) with cost \(mD_j\) in the first sweep and \(m(D_j-1)\) in the second. Every path between original vertices with auxiliary interior represents one allowed block, with exactly its cost. Conversely every block has such a path. A feasible prefix potential extends by assigning each version the minimum over activated members of \(P_{i-1}-mA_i\), computable by following the chain. These are the only auxiliary constraints. In particular an extension of the empty selection proves that no directed cycle costs less than zero.

Every flow with zero auxiliary demands projects in time linear in the compressed graph size. At a version append incoming original flow, tagged with its starting index and injection cost, to a queue received from the previous version of that block. Split the queue from its head to fill all arcs into original vertices. Pass the rest to the unique next version. Each split exhausts an injection or an exit arc. The projection gives \(O(n\log(n+1))\) original arcs counting multiplicity, and preserves cost and balance.

### Root perturbation and removal of degeneracy

Set \(L=n+1\) and use
\[
 w'_i=Lw_i+n+1-i,\qquad h'_0=Lh_0+n,\qquad h'_j=Lh_j-1\quad(1\le j\le n).
\]
The net outflow at all auxiliary vertices is zero. Take every arc capacity to be \(1+\sum_{h'_i>0}h'_i\). The neighboring arcs give feasibility. This cap leaves the uncapacitated minimum unchanged, since any feasible flow can lose all directed circulation without increasing cost, and the resulting path flow is bounded on each arc by total positive supply. This also proves existence of a minimum. Any returned optimum is uncapacitated-optimal. Integral flows can be requested. Integrality is also forced after eliminating undirected support cycles.

There exists an integer potential tight on all positive arcs. For the existence proof only, include every forward arc with its cost and the reverse of every positive arc with the negated cost. A negative cycle would decrease uncapacitated cost by pushing a sufficiently small amount along it. Shortest distances from a dummy source with zero arcs to all vertices suffice and are integral. Positive projected arcs are tight too, by summing along each constituent path. We will read the potential on original vertices from a tree and require no negative-weight shortest-path routine.

Process positive projected arcs one at a time, maintaining an undirected forest. If inserting \(a\to b\) would close a cycle, reduce this new flow while sending the same amount along the old forest path from \(a\) to \(b\). Increase flows aligned with the path and decrease those opposed. Stop when the new flow or an opposing flow vanishes. The update preserves balances and has cost zero by tightness. Delete every zero edge and insert the new edge if still positive. Parallel or opposite arcs are allowed. Positive edges always remain a subset of tight edges. Each edge enters and leaves at most once.

A proper nonempty component disjoint from root 0 cannot remain. Its net outflow would have to vanish, yet the sum of its \(h'\)'s equals minus its size modulo \(L\). Thus the final forest is a spanning tree on \(0,\ldots,n\). Set \(P_0=0\) and propagate the signed arc costs on the tree. This reproduces the tight feasible potential up to translation, so \(P\) is feasible and integral.

For any tree arc delete it and let \(S\) be the component at its tail. Its positive flow is \(h'(S)=Lh(S)+e\) with \(|e|\le n<L\). Hence the **integer** \(h(S)\) is nonnegative. Assign \(h(S)\) to that same arc. The tree cut equations give exactly the original balances \(h\). For example, root the tree and compute subtree sums in postorder, using a minus sign when the arc points from parent into child. At each vertex the child sums cancel its descendants. All positive original flows are still tight. Therefore
\[
  w\cdot x=-h\cdot P=\sum_{u\to v}h(S_{uv})\,c_{uv}.
\]
This proves optimality for the original objective and gives the cover of §2, with at most the \(n\) tree arcs. The use of \(L=n+1\) is justified by the **cut** bound. A bound on the sum of tie-breaking bonus weights alone would require a larger multiplier.

The tie-breaking sum is \(\sum_i P_i\). The resulting \(P\) maximizes this sum among original optima. Since the maximum of two feasible potentials is feasible, and the pointwise minimum is feasible as well, optimality of each implies optimality of their pointwise maximum and minimum by additivity. It follows that the returned \(P\) is the coordinatewise greatest original optimum.

### A second proof for arbitrary integer difference constraints

The multiplier \(n+1\) also works directly on the primal side, without any tree assumption. The argument applies to any system of integer difference constraints on \(0,\ldots,n\) with a perturbed optimum. Work with integer potentials before anchoring. Write
\[
 T(Z)=\sum_{i=1}^n w_i(Z_i-Z_{i-1}),\quad
 A(Z)=\sum_{i=1}^n (Z_i-Z_0).
\]
Both expressions are invariant under translation. Let \(P\) maximize \(L T+A\), and take any feasible \(Z\). Put \(e_i={\bf 1}_{Z_i>P_i}\). Both \(P+e\) and \(Z-e\) are feasible. Indeed, for an arc \(u\to v\), the former difference can increase only when \(Z_v>P_v\) and \(Z_u\le P_u\). In that case integrality gives \(P_v+1-P_u\le Z_v-Z_u\). Exchanging the roles of the endpoints in this comparison controls the latter difference when \(Z_u>P_u\) and \(Z_v\le P_v\).

Optimality of \(P\) gives \(L T(e)+A(e)\le0\). Since \(A(e)\ge-n\) and \(T(e)\) is integral, \(T(e)\le0\). Therefore \(T(Z-e)\ge T(Z)\). Translate \(Z\) upwards until \(Z\ge P\), preserving its score. Repeatedly replace \(Z\) by \(Z-e\), recomputing \(e\) each time. The largest positive gap decreases by one per step until \(Z=P\). This proves \(T(P)\ge T(Z)\) for every original competitor.

Finally take any original optimizer \(Z\), normalized by \(Z_0=P_0\). Feasibility of \(Z-e\) and original optimality give \(T(e)\ge0\), hence \(A(e)\le0\). As \(e_0=0\), every entry of \(e\) vanishes. This proves the greatest-prefix assertion for every perturbed optimizer. The proof is formalized in the accompanying Perturbation module.

**Sharpness for this specific uniform perturbation.** With arbitrary signed integer weights the multiplier \(n+1\) is best possible. Let \(w_1=-1\), all other weights zero and all jobs feasible together. At multiplier \(n\) taking the first job can tie for the perturbed optimum even though it reduces the true score. For nonnegative integer weights and \(n\ge2\), the smallest universally valid positive integer multiplier for this bonus is \(n\). In fact the exceptional case \(A(e)=-n\) forces \(e=(1,0,\ldots,0)\), hence \(T(e)=-w_1\le0\). In every other case the argument above goes through with \(L=n\). For sharpness use one machine, unit duration, all windows \([0,1]\), only \(w_n=1\) nonzero. Multiplier \(n-1\) makes jobs 1 and \(n\) tie, and any smaller positive multiplier favors job 1. This statement concerns the choice of optimizer. We retain \(n+1\) in the flow reduction, implementation and formalization to keep the uniform strict cut bound.

## 4. All optimal selections

Extend the computed \(P\) as in §3. Give each compressed arc slack length
\(s_{uv}=c_{uv}+P_u-P_v\ge0\). For each projected arc with **positive unperturbed flow**, add a direct reverse arc of length zero. Let \(\Delta(a,b)\) denote shortest-path distance in this slacked graph. Original vertices are mutually reachable via the neighbor arcs.

For another potential \(P+z\), feasibility amounts to \(z_v-z_u\le s_{uv}\) on the old arcs. Optimality for \(w\) additionally requires equality along every positive original-flow arc. The old forward path is tight on these arcs, so the new reverse arc imposes exactly that equality. Conversely every optimal prefix vector extends to the compressed graph, and the extension satisfies these equalities by the exact dual bound. Common translations are immaterial.

**Interval range formula.** Over all optimal selections, the attainable values of \(P'_b-P'_a\) are all integers in
\[
 [P_b-P_a-\Delta(b,a),\quad P_b-P_a+\Delta(a,b)].                    \tag{3}
\]
For fixed original \(a\), each set of endpoints, lower or upper, is attained simultaneously for all original \(b\).

Summing constraints along paths proves both bounds. The upper displacement vector is \(z_v^+=\Delta(a,v)\), the lower one \(z_v^-=-\Delta(v,a)\), by triangle inequalities. An auxiliary activation can occur after the last relevant query of its block. Such a vertex may not reach an original vertex. For the lower vector, put \(z_v^-=-n\) on these dead vertices and use \(-\min(n,\Delta(v,a))\) everywhere, interpreting infinity as larger than \(n\). For the upper vector use \(\min(n,\Delta(a,v))\). Capping distances preserves the triangle inequalities used here because all lengths are nonnegative. Distances between originals are at most \(n\), as each neighboring step costs zero or one. Thus these caps do not change the bounds on originals. For each integer \(t\ge0\), the pointwise minimum of \(z^-+t\) and \(z^+\) satisfies all displacement inequalities and equals zero at \(a\). It interpolates every integer at \(b\). Subtracting its value at 0 restores the anchor. This proves (3).

For \(a=0\), two runs of bucket shortest paths, forward and reverse, need only buckets \(0,\ldots,n\). Ignore larger tentative distances. Every vertex finalized once scans its outgoing arcs once, with one possible new bucket entry per scan and stale entries discarded. Time and space are linear in the compressed graph size. Other fixed anchors cost one such pair of runs each. The formula does not give a subquadratic bound for explicitly listing all \(n^2\) intervals.

For every job \(i\) at least one of its two neighbor arcs has zero slack. Formula (3) makes its status fixed exactly if vertices \(i-1,i\) are in the same strongly connected component of the zero-length arcs. Otherwise its other bit occurs in an optimum. To obtain a witness, take all vertices reachable by zero arcs from the head of its tight neighbor arc. The tail is outside. Decreasing the potential by one on this set preserves all displacement constraints and flips the bit, after translation back to root zero. All statuses need one linear-time component computation. One explicit changed schedule per queried flexible bit uses additional work. Checking only the two coordinatewise extreme prefixes would be insufficient. With three identical jobs competing for one slot at equal weight, both extremes skip the middle job although it is optional.

## 5. Cost models and sources

The forest update in §3 needs only link, cut, path minimum with an edge witness, and signed path addition. Store separate minima for aligned and opposed edges, swapping on path reversal, and apply opposite lazy increments to them. After a cancellation, find zero edges by querying the affected path and recursively querying both pieces after each cut. Each removed edge creates at most two such subqueries. The standard dynamic tree bound gives \(O(\log(n+1))\) amortized cost per operation. See [Sleator and Tarjan, 1983](https://www.cs.cmu.edu/~sleator/papers/Dynamic-Trees.htm) and the closely related [Kang and Payor, §4](https://arxiv.org/pdf/1507.08139#page=5). The uniform nonroot perturbation and subtree calculation have an established precedent, with the other sign convention, in [Ahuja, Magnanti and Orlin, Theorem 5.2, pp. 120–121](https://dspace.mit.edu/bitstream/handle/1721.1/49424/networkflows00ahuj.pdf#page=134). The tree primitive, perturbation technique, transshipment duality and shortest path inequalities are not novelty claims.

Here \(E=O(n\log(n+1))\), \(U=O(n^2(W+1))\), \(C=O(n^2)\) bound graph size, integral demands/capacities and absolute costs. Logarithms of bounds are padded below by 1.

* [Van den Brand et al., Theorem 1.1](https://arxiv.org/pdf/2309.16629#page=4), accepted at [FOCS 2023](https://focs.computer.org/2023/focs-2023-list-of-accepted-papers/), gives an exact deterministic min-cost flow algorithm in \(E^{1+o(1)}\log U\log C\) time in its model. Their [Lemma 4.1](https://arxiv.org/pdf/2309.16629#page=15) and its use in proving Theorem 1.1 provide integral output. For polynomially bounded integer weights this yields a deterministic \(n^{1+o(1)}\) graph-algorithm bound, plus the real-coordinate layer. This application depends on their theorem.
* [Wice, arXiv:2612.21496v2, Theorem 2.1, 25 December 2026](https://arxiv.org/pdf/2612.21496v2#page=2) states an expected-time randomized exact flow bound that would yield \(n\log^{O(1)}(n+W+2)\) for the graph layer on its specified word RAM. Its prescribed net inflow is \(-h'\). It also promises vertex prices, which §3 does not require. This **conditional refinement** uses a very recent preprint. No independent verification of its internal solver is claimed. The deterministic consequence above is independent of it.
* The supplied executable uses successive shortest paths and elementary tree traversals. Its time is \(O((M+1)E\log(E+2)+nE)\) arithmetic and graph operations, where \(M=\sum_{h'_i>0}h'_i\). Its space is \(O(E+n)\) words. It supplies an independent, slower demonstration of the reduction. Nothing in the experiments benchmarks the two fast flow theorems.

For the reference algorithm introduce a supersource and a supersink for the positive and negative balances. The zero selection gives an initial feasible potential by extension, with both new vertices given price zero. At each augmentation let \(D\) be the shortest reduced distance to the sink. Add all distances capped at \(D\) to the prices. These distances are known when Dijkstra settles the sink, because all still tentative distances are at least \(D\). The triangle inequality keeps every residual reduced cost nonnegative, and path edges become tight, allowing reversal. Integral augmentation saturates at least one path arc and pushes at least one unit. While any amount remains, some original supply and deficit remain, connected by the unsaturated neighbor arcs. After at most \(M\) augmentations the original flow has the correct balances. No original arc can carry more than \(M\), so with capacity \(M+1\) every original arc still has forward residual capacity. Reverse residual arcs force all positive flows tight. The final prices thus certify exact optimality. The extraction stage deliberately uses only the flows.

For polynomially bounded \(W\), the graph data outside the black box have \(O(\log(n+2))\) bits per number. More generally their bit lengths are \(O(\log(n+W+2))\), including the support reduction. For example, a current forest arc is a signed sum of input arc flows of a partial projection over a cut. Its magnitude is at most the sum of all projected flows, bounded by \(E(M+1)\). The time layer has separate costs. For integer inputs with at most \(B\) bits per time, clipping and decomposition need \(O(n\log(n+1))\) additions, subtractions or comparisons on \(O(B+\log(n+1))\)-bit numbers. The graph algorithm's own word model is inherited. With rationals a common denominator can have bit length linear in the total input size. Multiprecision conversion, normalization, arithmetic and output must be charged. The bounds for bounded integer weights do not automatically apply to arbitrary real rewards.

**Scheduling scope.** [Heeger and Molter, STACS 2025, Theorem 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol327-stacs2025/html/LIPIcs.STACS.2025.47/LIPIcs.STACS.2025.47.html) proves NP-hardness even without weights and W[2]-hardness in the machine parameter for unrestricted release/deadline order. Their §1 records earlier assignment methods for aligned unit times or common releases. Agreement and uniform processing allow (1), with no fixed-\(m\) hypothesis. This does not answer the processing-time parameter question for the unrestricted problem. [Hochbaum and Levin, 2006](https://epubs.siam.org/doi/10.1137/040603048) give fast algorithms for cardinality objectives over explicit consecutive-ones constraints. Here the block list can be quadratic and the objective is weighted. The earlier project results already contain the cyclic feasibility test, integer-coordinate compression and the tight-arc certificate method. The added content is a full sparse optimizer for real time data with an explicit solver interface, simultaneous extraction, and analysis of the optimal selections. It is a combination of structural observations and existing graph tools. No claim of worldwide priority or an optimal complexity bound for all \(m\) is made.

## 6. A multivariate terminal condition and its limit

This section allows arbitrary real rewards. Let \(n\ge1\) and \(r_n\le y_1\le\cdots\le y_m\le y_1+q\). Require the final completion on machine \(\ell\) to be at most \(y_\ell\). Denote the optimum by \(F(y)\). Use suffix counts \(S_a=\sum_{i=a}^n x_i\), with \(S_{n+1}=0\).

**Terminal lemma.** The extra constraints needed beyond (1) are exactly
\[
 S_a\le K_a(y)=\sum_{\ell=1}^m\left\lfloor(y_\ell-r_a)/q\right\rfloor,
 \qquad 1\le a\le n.                                                \tag{4}
\]
Necessity is suffix counting. For sufficiency assign selected jobs cyclically so the very last goes to machine \(m\), the previous one to \(m-1\), and so on, wrapping at 1. The suffix with \(s\) selected jobs gives machine \(\ell\) precisely \(\lfloor(s+\ell-1)/m\rfloor\) jobs. These numbers are nondecreasing with spread at most one. The same holds for the \(m\) terms on the right of (4). A nondecreasing integer list of spread at most one is uniquely determined by its sum, and each entry is nondecreasing in the sum. Thus (4) gives every per-machine suffix bound. The single-machine expansion from §1 now gives both the deadlines and \(T_n\le y_\ell\).

Define \(R y=(y_m-q,y_1,\ldots,y_{m-1})\) when \(y_m\ge r_n+q\). This rotated vector is again admissible and \(K(Ry)=K(y)-\mathbf1\). The last job may be put on machine \(m\) in the construction. With \(z_i=\min(y_i,d_n)\) and \(F_{\rm prev}\) referring to the first \(n-1\) jobs,
\[
 F(y)=\max\{F_{\rm prev}(z),\ w_n+F_{\rm prev}(Rz)\},
\]
where the second term is omitted if \(z_m<r_n+q\). All previous completions can be clipped at \(d_n\) because deadlines agree. Conversely a predecessor for \(Rz\) can be relabeled to leave machine \(m\) free at \(z_m-q\).

**Diminishing gain.** The function \(F(y)-F(Ry)\) is nonincreasing in coordinatewise order on its domain. Hence the strict acceptance region in the recurrence is upward closed.

For a proof let \(V(K)\) be the suffix-form optimum with the box \(S_a\le K_a\), for any nonnegative integer vector \(K\). The other constraints, including the selection-bit bounds, are differences. They are preserved by a common translation before anchoring, as well as coordinatewise minimum and maximum. If \(K\le L\), take optima \(S,T\) for \(K,L+\mathbf1\), respectively. Then
\[
 U=\min(S+\mathbf1,T),\qquad V'=\max(S,T-\mathbf1)
\]
are feasible for \(K+\mathbf1,L\), respectively. Both keep anchor 0 and \(U+V'=S+T\). The objective is linear in suffix counts, so
\[
 V(K+\mathbf1)-V(K)\ \ge\ V(L+\mathbf1)-V(L).
\]
Apply this with the two rotated boxes from (4). The unshifted minimum and maximum of two optimizers also show supermodularity of \(V\). This lattice argument is an application of translation submodularity after a sign change, a standard principle of [discrete convex analysis](https://kzmurota.fpark.tmu.ac.jp/paper/DCAbonn09.pdf#page=8).

**Failed scalar generalization.** Coordinatewise monotonicity need not yield a conjunction of one threshold per machine. Take \(m=q=2\) and \((r,d,w)=(1,3,3),(1,4,4),(2,4,5)\). At \(y=(3,5),(4,4),(3,4)\) the respective values of \(F\) are \(9,9,9\), and those of \(F(Ry)\) are \(7,5,4\). Gain less than 5 holds at the first two points and fails at their meet. A conjunction of coordinatewise thresholds would be closed under meets. A fourth job \((2,5,5)\) gives exactly this strict decision test on the three points. The vector result consequently provides neither the single-machine scalar data structure nor its all-prefix running time on multiple machines.

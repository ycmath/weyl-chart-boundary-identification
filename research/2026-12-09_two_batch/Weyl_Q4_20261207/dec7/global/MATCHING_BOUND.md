# Three-edge matchings and the two-batch lower bound

Let the first board be the bipartite graph T on 16 input and 16 output vertices. Write p=|T|, let b=B−p be the second budget, and let m_i be the number of unordered i-edge matchings in T. Under a uniform affine bijection g let Z be the set of first hits and j=|Z|. The 1-, 2- and 3-point transitivity of AGL(4,2) gives
$$
 E j=p/16,\qquad 240 E\binom j2=m_2,\qquad 3360 E\binom j3=m_3 .
$$
Indeed every three distinct inputs are affinely independent, and a specified ordered image triple is uniform over the 16·15·14 possibilities.

For each occupied cell e=(x,y), condition on g(x)=y. This is uniform over 20160 extensions. Its residual board, after deleting that row and column, has s_e=p−r_x−c_y+1 cells, where r_x,c_y are degrees. Each residual cell is hit with probability 1/15. Thus s_e=15 E[j−1 | g(x)=y]. Use the conditional flat-incidence inequalities (conditional.py, passing d=0, delta=1) on these maps. If the resulting lower bound on 15 E(j−1) is u, the integer s_e is at least ceil(u). Hence every occupied cell has r_x+c_y≤θ=p+1−ceil(u).

## A graph inequality

Let S=∑_v d_v²=p²+p−2m₂, since every conflicting edge pair is counted at its unique common endpoint. Let D=∑_{(x,y)∈T} r_x c_y≤p². On occupied edges write t_e=r_x+c_y≤θ. Then ∑_e t_e=S and ∑_e t_e²≤θS.

To count m₃, subtract from all triples those containing one or more conflicting pairs. There are C(p,2)−m₂ conflicting pairs. When two conflict pairs in a triple share their middle edge e there are C(t_e−2,2) choices. Triangles of the conflict graph are precisely triples of edges incident to one vertex, since T is bipartite. Inclusion-exclusion gives
$$
 m_3=\binom p3-(p-2)(\binom p2-m_2)+\sum_e\binom{t_e-2}2-\sum_v\binom{d_v}3.
$$
Expanding the last two terms gives 2∑_v C(d_v,3)+D−S+p. Their triple equals ∑_e t_e²+D−6S+7p. Consequently
$$
 3m_3-[3(p-2)-2(\theta-6)]m_2
 \le 3\binom p3-3(p-2)\binom p2+(\theta-6)(p^2+p)+p^2+7p .
$$

## Integer certificate

For either the conditional or global flat inequalities let A_i(z) be the incidence row calculated as in shadow.py. Every admissible board has E A_i≤0. For the conditional calculation the argument j denotes the number of residual hits. For the global calculation it denotes the total number of hits. Rank 11 requires at least 11 total queries returning a sign, so masks with fewer than 11−b first hits are impossible.

Given integer U>0, w_i≥0 and an integer a, the checker minimizes
$$
 h(z)=U f(z)+\sum_i w_i A_i(z)-a j(z)
$$
over every allowed hit mask by explicit enumeration. This proves E f≥(min h+a E j)/U. Conditional weights use a=0 and f=15j. Global weights use f equal to the left hand side of the displayed graph inequality with the matching moments replaced by their hit-mask expressions. An upper bound from the graph strictly below the certified lower bound contradicts feasibility. Vectors in matching_weights.json are verified by matching_bound.py without floating-point optimization. Rounding employed by the optional discovery script has no bearing on the checked result.

|B|p|s_e lower|θ|graph upper|positive gap numerator with denominator 160000000|
|---:|---:|---:|---:|---:|---:|
|79|63|47|17|−189504|267429895974|
|79|64|47|18|−195520|74266863296|
|79|67|50|18|−227800|107300940211|
|79|68|51|18|−239292|181684546432|
|80|63|47|17|−189504|261354252078|

All 65536 global masks and all 32768 point-conditioned masks are considered before the necessary first-hit count filter. The checker computes an a priori absolute bound on every fixed-width weighted sum. It switches to Python integer objects if the absolute-sum bound needs more than a signed 64-bit integer. Together with the separate global incidence exclusions for the other first sizes, the four rows at B=79 prove that the optimum is at least 80.

## Extended plane profiles

The executable source plane_profiles.cpp computes an upper bound on the number of feasible maps in an affine-plane fiber for every effective exterior budget from 0 through 27. Its inputs are the weights of the terminal board's exterior labels in the three exterior source cosets. In each coset a label specifies an affine extension value modulo the fixed restriction, is shared by at most four query inputs and can take one of 12 values. The three chosen labels satisfy an affine relation, so any two determine the third.

Let r be the initial rank on the fixed plane and s the common rank after interior terminal probes. Each candidate map needs at least 11−s exterior hits. Modulo all four plane signs, evaluation over one exterior coset has rank at most three: its restriction is affine in two plane coordinates. The three truncated exterior weights of a surviving map must consequently sum to at least seven. To normalize the budget, remove 4−s exterior probes, with priority given to fourth probes in individual labels. If enough fourth probes exist, truncation loses nothing. If fewer exist, all labels remaining have weight at most three, and each map retains at least (11−s)−(4−s)=7 raw hits. Truncate any residual fourth probes. At least s−r terminal probes were on the plane, so the normalized outside weights cost at most b−4+r in total.

For three profiles of counts of labels of weights one, two and three, fix a label in one coset of weight w. Its candidate maps form a matching between labels of the other two cosets, with permissible edges where the two weights sum to at least 7−w. An optimal cardinality matching is obtained by considering one side's labels in increasing weight and taking the smallest sufficient available weight on the other side. The exchange proof follows by replacing a larger matched weight at the current label with the smaller sufficient one, and moving the larger weight to any later affected label. Sum this bound over the fixed coset's labels, take the minimum across the three choices of fixed coset, then maximize over all three profiles under the budget. This introduces only integer counters. Each coset has at most 12 distinct labels, as enforced in the program.

The resulting caps at effective budgets 22 through 27 are respectively 9, 10, 12, 12, 13 and 14. The verifier extended_matching.py recomputes the finite table and replays its effect without altering the original certificates. For B=80, p=56, the exact bound 16 E j≥563928805/10000000 exceeds 56. Its additional checks at (B,p)=(80,55),(81,54),(81,55) agree with other independent exclusions.

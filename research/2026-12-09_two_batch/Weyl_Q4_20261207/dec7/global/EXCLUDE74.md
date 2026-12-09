# No 74-query opening can meet total budget 81

**Theorem.** For signed affine graphs over four binary wires, any 74-query opening costs at least 82 in two batches. There are no assumptions on the shape or symmetry of the opening. A 75-cell opening reaches 82; this theorem excludes one first size, not all 81-query designs.

Write V for the 16-point affine space. Each hidden chart is the graph of an affine permutation with an arbitrary quadratic sign. Let T contain 74 first addresses. Suppose seven final queries always suffice. Each graph must have at least four first hits since eleven independent evaluations are necessary. Its first occupied addresses identify the graph: if two different maps shared them, their agreement would be contained in an affine hyperplane, on which the evaluation rank is at most seven. Each graph would need four private final queries, and the two sets are disjoint. This gives eight. Choosing the all-plus phase makes this argument apply regardless of the sign dependence in the schedule.

## Hyperplane extensions of four-hit graphs

For a uniform graph write J for its number of hits. Then E J = 74/16. Let n_j count graphs with j hits. A graph with exactly four hits has k input hyperplanes containing all four hit inputs. If those points are affinely independent they span a hyperplane and k=1; otherwise they form an affine plane and k=3. On each such hyperplane there are seven other invertible affine extensions of the same restriction (eight choices in the opposite output half, including the given one). Their hits there are exactly the same four. Each extension has at least five first hits by the injectivity above.

Count the seven outgoing extensions per containing hyperplane with weight 1/k each. Any recipient g with j hits sees at most one originating four-hit graph per hyperplane H: it would have the same four H-hits and no hits outside, which fixes the full first signature. If Z is the recipient's hit input set, the incoming weight is at most the sum over H with |Z ∩ H|=4 of the reciprocal of the number of hyperplanes containing those four inputs. Write A_j for the maximum such sum at size j. Thus 7 n₄ ≤ Σ_{j≥5} A_j n_j.

For j=5,6 this weight is at most binom(j,4), since each four-subset across all its hyperplanes contributes at most one. For j≠8 the bound 15 also holds: at most one of each pair of complementary hyperplanes meets Z in exactly four points. For j=8 at least one complementary pair fails. Indeed, if all thirty hyperplanes met Z in four, counting pairs inside them would give 30·6=180, whereas each pair of the eight points lies in seven hyperplanes, yielding 7·28=196. Hence A₈≤28. For j≥13 there is no such hyperplane and A_j=0. The bounds imply, for every 5≤j≤16,

    2 binom(j,2) ≤ 20j − 75 − A_j.

For j=4 the same right side with +7 in place of −A_j equals 12. Taking expectations and using the outgoing weight bound yields 2 E binom(J,2) ≤ 20·74/16−75. Each nonattacking pair of first cells is on exactly a 1/(16·15) fraction of maps, so their number m₂ is at most 2100.

## A complete line is forced

If row and column degrees are r_i and c_i, counting conflicting pairs gives

    Σ r_i² + Σ c_i² = 2 binom(74,2) + 148 − 2m₂ ≥ 1350.

For a missing cell (x,y), prescribe g(x)=y. At each other input the output is uniform among the other 15 outputs. Thus the mean hit count is (74−r_x−c_y)/15≥4. In particular a degree-15 line is impossible.

For two rows of degrees a,b with distinct missing outputs, prescribe these two misses. The remaining outputs at each remaining input are uniform on 14 labels by 3-transitivity of AGL(4,2). Hence 74−a−b≥56 and a+b≤18. Without a complete row, every row has at least two missing outputs, so this holds for every pair of rows. It likewise holds for columns if none is complete.

Suppose neither side has a complete line. A degree list with maximum ≤9 and sum 74 has sum of squares at most 8·9²+2²=652. With maximum s=10,…,14 the remaining degrees are ≤18−s. Fill this cap greedily to maximize their sum of squares. The resulting upper bounds including s² are respectively 612, 562, 508, 470, 436. Thus 1304 is an upper bound for both degree lists together, in contradiction to 1350. A complete line exists. Transpose if needed, so that it is a complete row at input x₀.

## Residual lower bound at a known point

Fix any response g(x₀)=y and use x₀,y as the two origins. The other 15 inputs and outputs are the nonzero vectors on either side. The full linear group remains possible. Delete the known row and its column. The residual board has size s=59−c_y. Each map has ≥3 residual hits, since the removed cells contained exactly one occupied response. Distinct maps have distinct first residual signatures.

For three-hit residual maps use all *linear* hyperplanes containing the three inputs. Their number k is 1 or 3 according to the linear rank. Each has seven other invertible extensions. As before give each extension weight 1/k; every recipient has ≥4 hits, each of its hyperplanes receiving at most one origin's weight. At j=4 the incoming weight is at most binom(4,3)=4, by summing weights per possible triple. For all j≥5 the number of hyperplanes is 15, so the weight is at most 15. If these bounds are denoted B_j then 7 n₃ ≤ Σ_{j≥4} B_j n_j and 7+B_j ≤11(j−3). Adding 7 Σ_{j≥4} n_j gives mean residual hits at least 3+7/11=40/11. Each residual cell is occupied with probability 1/15. It follows that s≥ceil(600/11)=55. Therefore c_y≤4 for every y. Their sum could not exceed 64, contradicting 74.

All combinatorial bounds above have hand proofs. The accompanying Python replay evaluates the exact incoming caps on all 65,536 affine hit subsets and all 32,768 residual linear hit subsets. The full vectors are in exclude74.json.

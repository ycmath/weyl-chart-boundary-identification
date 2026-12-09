# A global two-batch lower bound at the four-bit endpoint

**Theorem.** An exact deterministic two-batch protocol identifying an unknown signed affine-permutation graph in the 16 by 16 chart, with arbitrary binary quadratic phase on its graph, has worst-case cost at least 75 scalar queries. The bound also applies to a zero-error randomized protocol with a uniform worst-case cap by fixing a coin outcome correct on the finite family. There is no restriction on the first board or on the phase dependence of the second batch.

Let V be the four-dimensional binary vector space. Write T for the first board, p for its size, and b=B−p for the second budget. We test B=74. Duplicated queries can be removed. The graph group has M=322560 elements, and there are 20160 maps through a cell. Compare maps after an all-positive first transcript. All maps with the same occupied first addresses receive exactly the same second board. On each such map, the queried occupied positions must span the 11-dimensional quadratic evaluation space. Indeed an invisible quadratic toggles the final sign without changing any query. A basis below means 11 independent evaluation addresses. An affine hyperplane supports at most seven independent restrictions of a quadratic. The indicator of an affine plane of dimension two is a quadratic.

## First-board directions

Choose a map with minimum first-hit count h. Relabel the output by its inverse so the map is the identity. Let H be the first diagonal hits and take the all-positive first transcript. The off-diagonal cells of the terminal union of boards must exclude every other graph. A graph avoiding these cells has first-hit set contained in H and hence equal to H by minimality. Its queried occupied cells would all be on the identity. Eleven such points cannot be common to two distinct graphs, whose agreement is empty or a proper affine flat.

For a nonzero difference a, the off-diagonal cells (x,x+a) project onto the eight points of V/⟨a⟩. If any affine plane in this quotient contains no terminal negative, switching each lifted input x in its inverse image to x+a gives an unexcluded affine permutation. The switch is affine because that inverse image is an affine hyperplane with affine indicator constant along a. Thus each of 15 directions requires four negatives projecting to an affine spanning set. Eleven occupied queries are also necessary, leaving only 74−60−11=3 excess negatives for all directions.

Denote the number of first negatives in one direction by e and its set of touched quotient points by S. For any affine plane P disjoint from S the switch avoids all first negatives, giving the same first-hit signature by minimality. The second board must measure at least four independent affine evaluations on the switched portion. In fact the affine indicator of that hyperplane times an arbitrary affine function on it is a quadratic supported there. If S is empty, opposite planes force eight new negatives. If |S|=1, seven planes avoid S and each available point belongs to four of them, forcing at least seven new negatives. If |S|=2, three planes avoid S and each other point is in at most two, forcing at least six. If |S|=3 then a plane avoids S, forcing four. If S is nonspanning and |S|=4, a plane likewise avoids it. These observations allow only the following (first edges, excess lower bound, exceptional) types under the total three-unit slack:
(4,0,no), (3,3,yes), (5,1,yes), (6,2,yes), (7,3,yes). A regular four-edge direction projects to an affine basis. If two members of H differ by a regular a, their common quotient point lies in an affine plane containing exactly one basis point. To see this choose any nonzero barycentric coordinate of that point and set that coordinate to one. Switching on this plane removes both first hits and gains at most one, contradicting minimality. Thus every difference of H belongs to an exceptional direction. Finally 16h≤p by the average hit count, and p≤63+h from the type list, giving h≤4. The 15-fold finite sum of those types and the difference-set lower bound from h-point subsets give the 16 strata in the receipt. This step allows extra boards, so every elimination remains necessary.

## Fourier bounds on hits and matchings

For nonzero input/output characters u,v and either parity offset c, restrict the candidates to v·g(x)=u·x+c. In the permitted half every graph may still have an arbitrary phase. A negative-priority adversary answers zero whenever one of the remaining candidates avoids the cell. Each positive cell then belongs to every graph avoiding the accumulated negatives. At termination these negatives alone must select a single map, since all phases can be taken positive. For each of the seven nonzero output displacements in ker(v), the previous switch argument applies (normalize using the terminal map and its inverse input displacement), all the switches preserve the prescribed parity, and at least four distinct negatives in that direction are needed. All such negatives are in the permitted parity half. Eleven occupied queries are needed too. The resulting cost within the half is at least 39. First queries in the opposite half add to this cost. Both offsets therefore give the Walsh bound

    |F̂(u,v)| ≤ 2(B−39)−p = C*,   F = 1_T.

Taking the Fourier expansion of the graph of g(x)=Ax+t shows that its hit count j is [p + Σ_{v≠0} (−1)^(v·t) F̂(Aᵀv,v)]/16. In particular j≤J=min(16,⌊(p+15C*)/16⌋).

Let m_i be the number of i-edge nonattacking matchings of the first board, and write r_x,c_y for its degrees. Parseval on its row and column sums gives

    225(C*)² ≥ Σ_{u,v≠0} F̂(u,v)² = 256p + p² − 16(Σ r_x² + Σ c_y²).
    m₂ = binom(p,2) − (Σ r_x² + Σ c_y² − 2p)/2.

Balancing each integer degree list at fixed total p gives a second lower bound on the sum of squares. These inequalities bound m₂ from above. Convexity of binom(j,2) at the overall mean j=p/16 gives a lower bound on m₂ via the second moment below.

The Heilmann–Lieb real-rootedness theorem for the matching polynomial and Newton's inequalities give log concavity of m_i / binom(16,i). For completeness on a simple board, let μ_G(z)=Σ_i (−1)^i m_i z^(|G|−2i) with |G| denoting the number of vertices. If Im z>0 the ratio μ_G/μ_(G−w) has positive imaginary part: by deletion recurrence it is z minus the sum over neighbors v of 1 / [μ_(G−w)/μ_(G−w−v)]. Induction from an empty graph gives nonvanishing and the assertion for each ratio. Real coefficients give real roots. Symmetry gives opposite root pairs, so the ordinary matching generating polynomial is a product of 1+λ_i t with λ_i≥0, padded to 16 factors by zeros. Newton's inequalities yield for i≥2 the integer bound

    m_i ≤ floor[binom(16,i) (m₂/120)^(i−1) / (p/16)^(i−2)] = U_i.

Use U₀=1,U₁=p. Reference: O. J. Heilmann and E. H. Lieb, *Theory of monomer-dimer systems*, Communications in Mathematical Physics 25, 190–232 (1972), https://doi.org/10.1007/BF01877590 .

## Bounds on first-signature multiplicities

For a fixed first-hit signature of size j, at most s=j+b addresses occupied by at least one candidate can be useful, namely these j cells and the whole second batch. Each candidate requires a basis within that union. Let L(j,s) be the safe upper implemented by fiber_cap.

* For two distinct maps the two bases share at most seven independent evaluations. At least 15 addresses are necessary. For three distinct maps at least 16 are necessary. If the useful universe has size 15, each 11-subset basis misses four elements and the missing subsets for different bases must be disjoint, since every pair of bases intersects in at most seven. Thus each address of the first basis belongs also to the second or third. Each pair agrees on an affine hyperplane, since they share seven basis elements. If the agreement hyperplanes H12,H13 coincide, all the first basis points are on that hyperplane. If the hyperplanes are complementary, maps 2 and 3 cannot agree anywhere. If they are nonparallel and distinct, their union omits an entire affine two-plane. Its indicator is a nonzero invisible quadratic on the first basis. All three cases contradict feasibility.
* For s≤17, any two bases intersect in at least five addresses, so the maps agree on a hyperplane. This also holds for all s if j≥5. For s=18 and j=3 or 4, if some pair agrees only on a plane K then the pair of bases requires all 18 addresses. The maps share all four points of K, including the completion of any three common inputs. Every other candidate agrees with both on all of K for that same reason. It can agree with each of those two maps on at most one nonzero coset of the direction of K. Thus one of the three nonzero cosets has no readings on the third graph and the corresponding plane indicator is invisible. The exceptional case can contain at most two maps.
* In the preceding regimes it remains to bound sets whose pairwise agreement is on hyperplanes. Regard each difference of affine maps as a linear map on augmented input space (x,1). Its rank is one, since vanishing on an affine hyperplane makes it a fixed vector times the affine indicator of the complementary hyperplane. A clique of pairwise rank-one differences from a fixed map either has a common image vector or a common affine functional. Indeed the difference of two rank-one maps with independent vectors and independent functionals has rank two. Once a pair has distinct image vectors and the same functional, every nonzero difference from the fixed map must have that same functional.
* For a common functional all maps coincide on its zero hyperplane, and their exclusive parts elsewhere are pairwise disjoint. Each map after the first requires at least four exclusive basis cells. This gives s≥7+4t for t maps. For a common image vector and j>0, move a shared first input to zero and normalize one candidate to the identity. The candidates become x→x+aℓ(x) for the same a≠0 and distinct linear ℓ with ℓ(a)=0 by invertibility. The eight possible ℓ are linear forms on a three-dimensional quotient. Enumerate every subset of forms containing zero. At quotient point x, if n forms evaluate to one among t forms, the cell incidence counts are n,n,t−n,t−n (two input lifts). A compatible family has at least j common inputs and the s largest cell counts must sum to at least 11t. This 128-subset test gives an upper bound, sufficient here. Outside the stated regimes the checker uses the trivial map-count bound. As an example, for j=3 and s=15,16,17,18 the respective bounds are 2,3,3,4.

## Integer certificate

Let n_j count affine maps with exactly j first hits. Each realized hit signature is a matching, so 0≤n_j≤min(M,L(j,b+j)U_j), with n_j=0 outside [h,J]. The first four factorial moments are obtained by counting matchings inside graphs. They give

    Σ n_j=M,   Σ j n_j=20160p,   Σ binom(j,2)n_j=1344m₂,
    Σ binom(j,3)n_j=96m₃.

Indeed AGL(4,2) is transitive on ordered tuples of length at most three with distinct entries, since any three points are affinely independent. A nonmatching triple contains a conflicting pair, hence m₃≥max(0,binom(p,3)−(binom(p,2)−m₂)(p−2)). The rook inequality supplies m₃≤U₃.

For t=1,2,3,4 put E_t=20160,1344,96,8 respectively. Each realized t-cell signature lies on at least E_t maps: four affinely independent inputs permit eight extensions of their image, and four coplanar inputs in a realizable pattern permit 96. Counting all pairs consisting of a t-subset of hits and a containing map gives

    E_t n_t ≤ L(t,b+t) Σ binom(j,t) n_j.

All these necessary conditions are linear in n_j after fixing integer m₂. The supplied witnesses are vectors of integers. For equalities A n=d use arbitrary weights, for inequalities A n≤d use nonpositive weights. For the resulting combination w a feasible histogram must satisfy

    w·d ≤ Σ_j n_j (wA)_j ≤ Σ_j cap_j max(0,(wA)_j).

The verifier recomputes every coefficient and confirms a strict reverse inequality in every admissible (p,h,m₂) case. It handles all 4,638 cases in the 16 strata, so B=74 is impossible for arbitrary first boards. Sums, divisions, floors and separating tests in verify_lower74.py use Python integers. The optional find_separators.py uses SciPy only to discover candidate weights. Run python3 verify_lower74.py from any directory with separators74.json beside the script.

## The first size at budget 81

The separate direction_bounds.py enumerates all 256 sets S of touched quotient points. For every untouched plane, selected new lifts in its inverse image must affinely span that three-dimensional hyperplane. For a fixed S, additional points over S affect none of these tests and do not enlarge its projected span. Enumerating subsets of lifts outside S therefore gives a valid lower bound on the additional negative count needed for these conditions. For e=0,1,2,3 first negatives the terminal count is at least 10,9,8,7; for e≥4 it is at least e. At slack 81−71=10, the savings 4,3,2,1 in first negatives relative to four per direction therefore cost 6,5,4,3 units. The largest possible total saving is six. Consequently p≥54+h. This argument makes no assumption on where first cells lie in the full chart.

The positive control positive_control.py enumerates all 322,560 affine maps on the feasible 75+7 protocol. Its true first-hit histogram (100,800 maps with four hits, 221,760 with five) satisfies all nine linear rows and all coordinate caps at budget 82.

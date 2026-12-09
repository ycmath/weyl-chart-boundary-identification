# A finite lower-bound certificate for two batches at q = k = 3

The scalar oracle has an affine permutation graph on the 8 × 8 grid. Its occupied entries carry an arbitrary even-parity pattern of eight sign bits. All-positive signs form a valid assignment on every graph. Any protocol reconstructing the signed chart must read at least seven occupied positions on every realized transcript, since two unread signs could both be flipped. The proofs below use all-positive first answers for every graph in a common occupancy fiber. In particular, they also apply when the second batch is allowed to depend on observed signs.

## Lower bound accounting

Write T for the first batch, p for its size and B for the total budget. Repeated addresses can be removed. Choose a graph with the minimum first-hit count h. Normalize that graph to the identity by an affine relabeling of output. Denote its set of first diagonal hits by H. The minimum fiber is the set of maps with the same occupied first addresses as the identity. After the all-positive first transcript there is a common union U of the first and second batches, of size at most B. All graphs in the fiber must have at least seven entries in U.

Consider the negative (off-diagonal) elements of U. They must isolate the identity among all affine maps. Indeed, a map avoiding those positions has first hits contained in H. By minimality they equal H. Thus it is in the fiber. All its measured nonzeros lie on the identity, and there are at least seven. Distinct affine permutations agree on an affine flat of size at most four. Hence it is the identity. In particular, for every nonzero input difference a and every two of the four unordered pairs {x,x+a}, at least one directed a-edge of those pairs must occur among the negatives of U. Otherwise the permutation swapping precisely these two pairs survives. It is affine because their union is a hyperplane with an affine indicator constant along a. At least three directed negative positions are necessary per direction.

Let e be the number of first negative directed edges of a given difference a and m the number of distinct pairs among them. If m≤2, any transvection swapping two untouched pairs avoids all first negatives. Its first hits are contained in H, and minimality implies that they equal H. There are four entries of this transvection away from the switched pairs and four on them. As seven must be read, any two untouched pairs need at least three of their total four directed a-edges in U. Thus among all 4−m untouched pairs at most one misses one edge and no pair misses two. These newly measured negatives number at least 2(4−m)−1; they are distinct from the first e. For each direction put

    loss(e,m) = e−3 + (7−2m if m≤2 else 0).

Every feasible protocol satisfies

    sum over a ≠ 0 of loss(e_a,m_a) ≤ B−28,

since seven positive measurements and three negative measurements per direction already cost 28. All losses are nonnegative. The only zero-loss type is (e,m)=(3,3).

On any two pairs in the same direction, the number of selected reversed edges is at least the number of H-vertices in those pairs, since swapping the two pairs cannot decrease the first-hit count below its minimum. This is a per-domain check independent of other directions. If two elements of H differ by a, direction a cannot have the zero-loss type: swap their pair and the unused pair (or one singly marked pair if their own pair is unused). Both original hits are removed and at most one new entry appears. At budget 31 this means every nonzero difference of H lies among at most three positive-loss directions. Thus h≤4. Any 4-point H is an affine plane: translating one point to zero, the other three differences must be closed under addition because there are at most three directions. For h≤4, affine relabeling of both coordinates can therefore take H to {0,...,h−1} in bit-vector notation. For B=31, sum e ranges from at least 19 to at most 24. Indeed, the only allowed types spending fewer than three directed edges are (e,m)=(1,1) at loss 3 and (2,2) at loss 2; positive loss totals at most 3. Consequently 19≤p≤28.

## Tests on partially prescribed graphs

In the search, the unknown bits are the first negative rings D = T outside the diagonal. The diagonal entries are known. Every individual graph g has at least h first hits. Moreover, if g contains H and avoids D, then g belongs to the minimum fiber. To measure at least seven entries on g needs at least 7−|g∩diag| off-diagonal entries, all new. On the identity branch the available number of additional negative queries is at most B−(p−h)−7. Whenever the former number is greater, g must meet D.

Further constraints hold beyond the minimum fiber. Let a selected family of affine maps coincide on C and have union of varying positions R, disjoint from C. If T avoids R all these maps give the same positive first transcript and only |T∩C| of the first queries are occupied on their union. If at least L distinct positions of their union must be measured collectively, then

    T meets R, or |T∩C| ≥ p+L−B.

The checker uses two lists of genuine families.

1. For each of the fourteen affine input planes, group maps by their restriction to that plane. Each class of four affine extensions has the same four graph positions C there. Their respective four-element sets off the plane are disjoint. For each j=2,3,4 take every j-subset of extensions. If c≤4 common entries are measured, at least c+j(7−c) distinct occupied entries of the union are necessary. Its minimum over c is 4+3j.
2. For any two distinct maps with |C|=c, at least 14−c distinct positions are necessary. It suffices to supplement the first list by those pairs with c≠4 whose union meets at most four nonzero directed-difference classes. Omitting other constraints only enlarges the search space.

After removing known diagonal bits, each implication is converted to ordinary positive clauses: if k cells are required from a pool of n available cells whenever the alternative set is missed, every subset of the pool of size n−k+1 appended to the alternative must be hit. If k>n the alternative must be hit, and if k≤0 there is no constraint.

## Finite enumeration and replay

The Python program enumerates directional count types with loss sum ≤3, exact number of negative edges p−h, and no regular direction joining two H-vertices. The affine stabilizer of H acts on their seven direction labels, allowing duplicate count-type profiles to be removed. It enumerates every directed-edge subset in every remaining count-type domain and applies the two-pair minimum check. This leaves 17 nonempty (p,h) strata, representing 88 count-type profiles. The C++17 verifier searches the cartesian product of the seven domains in each profile. A positive clause is tested on the last domain that could hit it. If already assigned positions miss it, choices for that last domain must hit the clause. This is simple exhaustive elimination and requires no external optimization software.

Run in a directory containing both sources:

    python3 endpoint_lower32.py --output endpoint_lower32.json

The receipt records 733,230 search nodes over all strata and zero surviving assignments. Also checked is a valid 32-query protocol with first batch the columns {0,1,2,4} excluding output 4. The driver verifies that its minimum support normalization, directional profile, domains and every generated clause at budget 32 pass. The user-supplied upper bound and the finite lower certificate give Q₂ = 32.

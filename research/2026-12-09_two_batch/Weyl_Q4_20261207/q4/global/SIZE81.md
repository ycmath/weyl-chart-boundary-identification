# Any 81-query two-batch protocol must start with at least 56 cells

This is a necessary condition for the full four-bit chart, with arbitrary first-board geometry. The second batch can use the signed first transcript. Use the minimum first graph normalized to the identity and positive first signs as in PROOF.md.

For v≠0 let X_v be the set of first inputs at cells (x,x+v), with e_v=|X_v|. A first negative in that direction touches one quotient point in V/⟨v⟩. All switches x↦x+v f(x mod v) for affine f vanishing on the touched points avoid the first negatives, so have exactly the same occupied first cells by minimality. In particular the switched areas contain no original first hits. Write h for the identity's first hits, d for its total measured diagonal points, and a_v for new readings of direction v. Each graph in this first fiber needs 11 occupied readings.

## Local counts

If a quotient affine plane avoids all touched points, the new measured lifts over that plane must affinely span its lifted three-dimensional hyperplane. This follows by multiplying its indicator by an affine function on the hyperplane. Terminal projected negatives also span the full quotient. For each of the 256 possible touched sets S, direction_bounds.py enumerates all subsets of the available lifts (domain size 16) that satisfy these conditions. New points over already touched quotient coordinates cannot enlarge their projected span and belong to none of the avoiding planes. Thus ignoring those points in this enumeration preserves a necessary bound. The minimum additional negatives for |S|=0,1,2,3 are 10,8,6,4. For four touched coordinates it is zero or four according to whether they span. If e_v=0, the undetected parallel translation x↦x+v needs 11 queries, all on that direction. Consequently the terminal negative count in a direction is at least 11,9,8,7 for e_v=0,1,2,3 respectively, and at least e_v otherwise.

Fifteen directions already require four negatives each, in addition to the eleven diagonal addresses. The overhead above 71 is ten, giving costs 7,5,4,3 when replacing a baseline first count of four by 0,1,2,3. Counts e>4 cost e−4. Also p=h+Σ e_v and 16h≤p. Enumerating multisets with cost at most ten gives just four possibilities for p≤55. Unlisted directions have four first edges.

| p | h | first counts different from four |
|---:|---:|---|
|54|0|1, 1|
|55|1|1, 1|
|55|0|1, 2|
|55|0|0, 3|

## Shared diagonal budget for singleton and doubleton directions

For e_v=1, the eight affine functionals vanishing at its touched quotient coordinate form a three-dimensional vector space. All eight maps share the two lifted diagonal cells over that coordinate. Elsewhere exactly half take each of the two displacements. The old v-edge cannot be occupied by any of them. Thus the number of counted incidences is at most 4(d+a_v+2). It is at least 77+d, since the identity has d measured hits and the other seven maps each have at least eleven. Also a_v≥8 from the local tests.

In both (1,1) cases, writing v,w for the directions gives d+a_v+a_w≤81−p+h=27. Since d≥11 and both a's are at least eight, this forces d=11 and a_v=a_w=8. Even one family would then have only 4(11+8+2)=84 incidences although it needs 88.

In the (1,2) case write e_v=1, e_w=2. Then d+a_v+a_w≤26 and a_w≥6. If the two w cells touched the same quotient coordinate, a_w≥8, contradicting 11+8+8>26. Otherwise the common affine annihilators of two quotient coordinates form a four-map family. The four common inputs are the lifts of the two coordinates, with a balanced choice of displacements elsewhere, and neither old w edge is useful. The singleton direction requires d+a_v≥20 by counting 88 incidences. Hence a_w=6 and d+a_v=20, at which value the incidences are at most 88 and d=11. The other family has at most 2(11+6+4)=42 incidences where it requires 44.

## An empty direction and a three-edge direction

The remaining profile has h=0, p=55, e_v=0 and e_w=3. The 26 new cells must consist of exactly eleven diagonal cells, eleven cells in direction v and four in direction w. The second allocation follows from the parallel translate. There is no new cell in direction z=v+w.

From the minimum identity, some affine plane in the w-quotient avoids all three old w-cells. Its lifted hyperplane P contains no input of X_w, and the four new w-inputs must affinely span P. From the parallel translation by v the same zero first transcript is obtained. Make it the identity by translating the outputs by v. The very same three first cells and four new cells now have direction z, imposing a z-invariant hyperplane likewise spanned by those same four new inputs. Therefore this is the same P. The direction space of P contains D=⟨v,w⟩, and P is the union of two D-cosets.

Each of the four D-cosets has four inputs, and |X_z|=4. The following constructions give an affine permutation with zero first signature and an entire affine two-plane of its support unread even after both batches.

* If a D-coset has no X_z, give it displacement z. Give a different D-coset inside P displacement w. Give the two remaining cosets displacements zero and v. This displacement depends affinely on V/D since every bijection between two affine planes of order two is affine (AGL(2,2) has all 24 permutations). The resulting map translates within each coset and is bijective. Every first query misses it by the choices of displacements. Its four z-inputs form an unread affine two-plane.
* Otherwise X_z has exactly one point in each D-coset. In P/⟨v⟩ these two points project to distinct labels. The remaining two labels form an affine line. Its lift K is a v-invariant affine two-plane disjoint from X_z. Choose an affine bit m, constant along v, with K={x∈P:m(x)=1}. Such an m comes from extending an affine functional on P/⟨v⟩ to V/⟨v⟩. The map x↦x+w 1_P(x)+v m(x) is affine. It preserves P and its complement, and on either piece differs by a constant translation from the invertible map x↦x+v m(x), whose square is the identity. It uses displacement w only inside P; the first board has no w-inputs there. It uses z only on K, which misses X_z. Displacements zero and v always miss the first board. All four inputs of K are unread.

The indicator of the unread two-plane is a nonzero quadratic invisible on the terminal board of that zero first transcript. This excludes the last profile. Alongside the average first-hit obstruction p+11−⌊p/16⌋≤81, the remaining first sizes lie in [56,74]. An admissible size alone does not imply a protocol.

size81_check.py reproduces the short-profile list and incidence exclusions. It also sends (v,w,P) to (1,2,{0,…,7}) by coordinates and independently checks a witness for all 1,820 choices of X_z. In the 1,564 cases with an empty coset and 256 transversal cases it checks affinity, bijectivity, allowed displacements, avoidance of prescribed first cells and the dimension-two unread plane. Its receipt is size81_receipt.json.

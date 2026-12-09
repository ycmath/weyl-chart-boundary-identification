# Attaining the fully adaptive optimum with a bounded number of batches

Let N=2^q. The hidden chart is an affine permutation f of F₂^q with a quadratic sign on its graph, including its constant sign. Each query reports zero off the graph and the sign on the graph, after applying the known chirp correction. For q≥2 the procedure below achieves the optimal q(N−1)+D₂(q) total queries with at most floor((q+5)/2) batches. For q=3 the separate 18-query opening improves the batch bound to three. For q=1 there is the usual two-batch search of two positions followed by the missing sign, with worst-case cost three.

**First pair.** The affine basis is 0,e₁,…,e_q. Query all rows except one shared output label at the two input columns 0,e₁. At least one of the columns produces its positive response. Both images are determined even if the other column misses. At most 2(N−1)−1=2N−3 zeros occur, exactly the two elementary sequential zero budgets (N−1)+(N−2). Any positive response yields its actual sign. A missing image leaves its sign unread.

**Subsequent pairs.** Suppose the images of all basis points handled so far have known affine span A. Write V for its vector space of differences, s=|V|. A single previously handled image may still be unresolved within a known coset of a previously known subspace. This does not enter the definition of the current batch: A itself is already determined. Two new independent frame points must have distinct nonzero output cosets relative to A in the quotient by V. Choose any one coset C disjoint from A. At each new input query every output outside A union C, simultaneously. There are 2(N−2s) queries. At most one misses its true output completely, because at most one of the two true outputs belongs to C.

If an input misses, the image is in the known coset C. On the next batch test s−1 of its elements. Either a true sign is read or the unqueried image is inferred, without its sign. Before those tests return, the enlarged affine span is already known exactly: compute the span from A, the observed outputs, and any representative of C in place of an unresolved output. Changing that representative by an element of V leaves the span unchanged. Therefore these s−1 tests can go into the same frozen batch as the next pair or as the final singleton.

A pair with a miss produces at most 2(N−2s)−1 zeros at its first stage and s−1 at its deferred stage. With two hits it produces at most 2(N−2s)−2 zeros and no deferred stage. In either case its overall zero budget is at most
\[
2N-3s-2=(N-s-1)+(N-2s-1).
\]
A remaining singleton queries all but one output outside the known affine span of size s and incurs at most N−s−1 zeros. This singleton's batch also resolves any pending image. If instead the final group is a pair, allow one cleanup batch when it leaves an unresolved image.

**Sign completion and accounting.** The zero budgets telescope as those for a standard affine basis:
\[
(N-1)+\sum_{i=1}^q (N-2^{i-1}-1)=q(N-1).
\]
Every pre-interpolation positive was read at one of the q+1 frame inputs. It is read at most once, since a deferred test at an input is made only after that input missed. Having now determined the affine map, use a final frozen batch to read any still-missing signs at inputs of weight at most two. This set includes every frame input. Exactly D₂(q) positive signs have been read in total and they interpolate the whole signed chart. Thus the cap is q(N−1)+D₂(q). A graph position inferred by elimination was never credited as a sign observation.

The first batch handles two frame inputs. Among the remaining q−1 inputs, paired stages take floor((q−1)/2) batches. For even q there is a final singleton batch, and for odd q a final deferred-lookup batch can be necessary. One last batch completes the signs. This gives floor((q+5)/2) in either parity for q≥2. The query bound is optimal by the separate punctured-grid lower bound; this is an upper bound on the number of batches sufficient for that cost.

**Exact replay.** round_pipeline.py checks the complete map and ANF coefficients, no repeated address, total query bound, and batch bound. For each 2≤q≤8 it tests 120 seeded instances and one explicit worst-case map. In that map the shared first hole is attained; each subsequent pair puts one output in the omitted coset and omits its true value during the deferred lookup. When a singleton is present its true output is also the omitted output. Each stage exhausts its zero allowance. The result file records the attained worst counts and batch sizes. No claim about sampling noisy quantum hardware is used.

# A 71-cell opening needs more than ten final queries

Let Z be the hit input subset of a uniformly random affine permutation on a fixed first board. If ten final cells suffice then Z is nonempty: an empty first transcript on that graph leaves eleven independent signs. Every unsigned first signature with at most four hits must be unique. Indeed two distinct graphs need at least 22−7=15 independent-basis addresses in their union, whereas the first hit count plus the second budget is then at most 14.

For a fixed input flat X of dimension t, group maps using their full restriction to X. There are E_t=20160,1344,96,8 invertible extensions for t=0,1,2,3. Within each such class the first hits in X and all their addresses are fixed. If that intersection has size k≤4, at most one extension can have no further hit outside X, by the uniqueness just proved. Sum over restrictions and X. For any specified shape of W=Z∩X of size k, writing C(Z) for the number of flats with that intersection shape gives

    E[(E_t 1_{|Z|=k}−1) C(Z)] ≤ 0.

This is an inequality on one first response refined by a known affine restriction; no distribution on first masks is used. For (t,k)=(0,1),(1,2),(2,3),(2,4),(3,4), use respectively any singleton, pair, triple, four-point affine plane, four affinely independent points, and denote the integrands L₁,…,L₅. The finite inequality

    454 |Z| + L₁(Z)+L₂(Z)+7L₃(Z)+3L₄(Z)+34L₅(Z) ≥ 2015

holds for all 65,535 nonempty subsets Z. The accompanying standard-library script regenerates every flat and checks every subset directly. Taking expectations and using E|Z|=p/16 yields 454p≥32240, whereas 454·71=32234. Thus p≥72 if the final budget is at most ten; p=71 cannot meet a total cap of 81.

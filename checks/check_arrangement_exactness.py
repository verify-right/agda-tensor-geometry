"""Is the additive arrangement complex exact in the middle for more than two subgroups?

For subgroups A_1..A_n of an abelian group X the deletion complex of `Algebra.DeletionComplex` has
    C^{-s} = sum over |U| = s of the intersection of the A_i for i in U,
with the signed boundary. `Algebra.MayerVietoris` proves exactness at every spot for n = 2. This script tests n = 3
over F_2 by linear algebra: it builds the complex for a chosen arrangement of subspaces of F_2^d and computes the
dimension of the homology at degree -1,
    dim H^{-1} = dim ker(C^{-1} -> C^0) - rank(C^{-2} -> C^{-1}),
so H^{-1} = 0 is exactness in the middle.
"""
from itertools import combinations

def rref(rows, ncols):
    """Row reduce over F_2; returns the pivot count."""
    rows = [r[:] for r in rows]
    rank = 0
    for col in range(ncols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                rows[i] = [(a + b) % 2 for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank

def span(vectors, d):
    """All elements of the span of the given vectors in F_2^d."""
    out = {tuple([0] * d)}
    for v in vectors:
        out |= {tuple((a + b) % 2 for a, b in zip(w, v)) for w in out}
    return sorted(out)

def intersect(subspaces, d):
    """Elements common to all the given subspaces (as element sets)."""
    if not subspaces:
        return span([], d)  # the empty intersection is taken to be 0 here: see note below
    common = set(subspaces[0])
    for s in subspaces[1:]:
        common &= set(s)
    return sorted(common)

def basis_of(elements, d):
    """A basis of a subspace given by its element list."""
    chosen = []
    for v in elements:
        if rref(chosen + [list(v)], d) > rref(chosen, d):
            chosen.append(list(v))
    return chosen

def homology_middle(lines, d):
    """dim H^{-1} of the arrangement complex of the given subspaces of F_2^d."""
    n = len(lines)
    singles = [basis_of(lines[i], d) for i in range(n)]
    dims1 = [len(b) for b in singles]
    # C^{-1} -> C^0 : (a_1,...,a_n) |-> sum a_i (signs are units over F_2)
    rows = [vec for b in singles for vec in b]
    rank10 = rref(rows, d)
    dimC1 = sum(dims1)
    ker10 = dimC1 - rank10
    # C^{-2} -> C^{-1} : the pairwise intersections, each mapped into two coordinates
    pairs = list(combinations(range(n), 2))
    rows2 = []
    offsets, acc = [], 0
    for dd in dims1:
        offsets.append(acc)
        acc += dd
    for (i, j) in pairs:
        inter = basis_of(intersect([lines[i], lines[j]], d), d)
        for v in inter:
            row = [0] * dimC1
            # express v in the chosen bases of A_i and A_j: over F_2 each basis is a basis of the same space,
            # and for the rank count it is enough to place v's coordinates in both blocks
            for (blk, bas) in ((i, singles[i]), (j, singles[j])):
                coords = solve(bas, v, d)
                for t, c in enumerate(coords):
                    row[offsets[blk] + t] = (row[offsets[blk] + t] + c) % 2
            rows2.append(row)
    rank21 = rref(rows2, dimC1) if rows2 else 0
    return ker10 - rank21, ker10, rank21

def solve(basis, v, d):
    """Coordinates of v in the given basis over F_2 (basis assumed independent and v in its span)."""
    k = len(basis)
    for mask in range(1 << k):
        acc = [0] * d
        for t in range(k):
            if mask >> t & 1:
                acc = [(a + b) % 2 for a, b in zip(acc, basis[t])]
        if acc == list(v):
            return [(mask >> t) & 1 for t in range(k)]
    raise ValueError("v not in span")

d = 2
L1 = span([[1, 0]], d)
L2 = span([[0, 1]], d)
L3 = span([[1, 1]], d)

h2same = homology_middle([L1, L1], d)
h2 = homology_middle([L1, L2], d)
h3 = homology_middle([L1, L2, L3], d)
print(f"one line twice:       dim H^-1 = {h2same[0]}  (ker = {h2same[1]}, image = {h2same[2]})")
print(f"two lines in F_2^2:   dim H^-1 = {h2[0]}  (ker = {h2[1]}, image = {h2[2]})")
print(f"three lines in F_2^2: dim H^-1 = {h3[0]}  (ker = {h3[1]}, image = {h3[2]})")
print()
print("Reading: for two subgroups the middle is exact in both tests, and the first is the nontrivial one: with")
print("A_1 = A_2 the kernel of C^-1 -> C^0 is one-dimensional and the intersection fills it exactly.")
print("Reading: for two subgroups the complex is exact in the middle, which is the theorem proved in")
print("Algebra.MayerVietoris. For three lines through the origin of a plane it is not: (1,0) + (0,1) + (1,1) = 0")
print("is a cycle in C^-1, while every pairwise intersection is zero, so C^-2 = 0 and the cycle cannot bound.")
print("Hence no Mayer-Vietoris statement for three or more subgroups can assert exactness in the middle; the")
print("homology there measures the failure of distributivity in the subgroup lattice.")

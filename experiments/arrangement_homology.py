"""Homology of the subspace deletion complex C^{-s} = ⊕_{|U|=s} ∩_{i∈U} A_i over F_p.
Differential: c ∈ A_U  ↦  Σ_{i∈U} (-1)^{#{j∈U: j<i}} c ∈ A_{U∖i}.  Prints dim H^{-s}, s = 0..n."""
import itertools, sys

def rank(rows, p):
    M = [list(r) for r in rows]; r = 0
    if not M: return 0
    cols = len(M[0])
    for c in range(cols):
        piv = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        M[r] = [x * inv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] % p:
                f = M[i][c]; M[i] = [(a - f * b) % p for a, b in zip(M[i], M[r])]
        r += 1
    return r

def basis(vectors, p):
    """Row-reduced basis of the span."""
    out = []
    for v in vectors:
        if rank(out + [v], p) > len(out): out.append(list(v))
    return out

def intersect(B1, B2, dim, p):
    vecs = [v for v in itertools.product(range(p), repeat=dim)]
    span = lambda B: {tuple(sum(c * b[k] for c, b in zip(cs, B)) % p for k in range(dim)) for cs in itertools.product(range(p), repeat=len(B))} if B else {tuple([0]*dim)}
    S = span(B1) & span(B2)
    return basis([list(v) for v in S if any(v)], p)

def homology(subspaces, dim, p):
    n = len(subspaces)
    full = [[int(i == j) for j in range(dim)] for i in range(dim)]
    A = {}
    for s in range(n + 1):
        for U in itertools.combinations(range(n), s):
            B = full
            for i in U: B = intersect(B, subspaces[i], dim, p)
            A[U] = B
    # coordinates: C^{-s} = ⊕ A_U, element = list of coefficient blocks; map into ambient blocks
    def chain_basis(s):
        return [(U, b) for U in itertools.combinations(range(n), s) for b in A[U]]
    def d_matrix(s):  # rows: basis of C^{-s}, as vectors in ambient ⊕_{|V|=s-1} F_p^dim
        Vs = list(itertools.combinations(range(n), s - 1)); idx = {V: k for k, V in enumerate(Vs)}
        rows = []
        for U, b in chain_basis(s):
            row = [0] * (len(Vs) * dim)
            for pos, i in enumerate(U):
                V = tuple(x for x in U if x != i); sign = 1 if pos % 2 == 0 else p - 1
                for k in range(dim): row[idx[V] * dim + k] = (row[idx[V] * dim + k] + sign * b[k]) % p
            rows.append(row)
        return rows
    dims = [len(chain_basis(s)) for s in range(n + 1)]
    rk = [0] + [rank(d_matrix(s), p) for s in range(1, n + 1)] + [0]
    return [dims[s] - rk[s] - rk[s + 1] for s in range(n + 1)]

if __name__ == "__main__":
    # three lines in F_2^2
    print("3 lines F2^2:", homology([[[1,0]],[[0,1]],[[1,1]]], 2, 2))
    # four lines in F_3^2
    print("4 lines F3^2:", homology([[[1,0]],[[0,1]],[[1,1]],[[1,2]]], 2, 3))
    # coordinate (distributive) arrangement in F_2^3
    print("coord planes F2^3:", homology([[[1,0,0],[0,1,0]],[[0,1,0],[0,0,1]],[[1,0,0],[0,0,1]],[[1,0,0]]], 3, 2))
    # four planes in F_2^3 in general position
    print("4 planes F2^3:", homology([[[1,0,0],[0,1,0]],[[0,1,0],[0,0,1]],[[1,0,0],[0,0,1]],[[1,1,0],[0,1,1]]], 3, 2))
    # four lines in F_2^3 spanning, generic
    print("4 lines F2^3:", homology([[[1,0,0]],[[0,1,0]],[[0,0,1]],[[1,1,1]]], 3, 2))

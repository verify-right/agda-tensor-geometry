"""Numerical check: arrangement complex of a product arrangement satisfies Künneth over F_p.
Chains: C_k = ⊕_{|U|=k} A_U, A_U = ∩_{i∈U} A_i (A_∅ = V), differential deletes indices with sign (-1)^t
(t = position of the deleted index in U), as in Presentation.DeletionMatrix (block recursion [[D,I],[0,-D]]).
Product: subspaces A_i⊗F^p and F^n⊗B_j of F^n⊗F^p."""
import itertools, random, sys

def rank(M, p):
    M = [r[:] for r in M]; rk = 0; cols = len(M[0]) if M else 0
    for c in range(cols):
        piv = next((r for r in range(rk, len(M)) if M[r][c] % p), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], p - 2, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] % p:
                f = M[r][c]; M[r] = [(a - f * b) % p for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk

def kernel(R, n, p):
    """basis of {x : R x = 0} as list of vectors"""
    if not R: return [[int(i == j) for j in range(n)] for i in range(n)]
    M = [r[:] for r in R]; pivs = []; rk = 0
    for c in range(n):
        piv = next((r for r in range(rk, len(M)) if M[r][c] % p), None)
        if piv is None: continue
        M[rk], M[piv] = M[piv], M[rk]; inv = pow(M[rk][c], p - 2, p)
        M[rk] = [x * inv % p for x in M[rk]]
        for r in range(len(M)):
            if r != rk and M[r][c] % p:
                f = M[r][c]; M[r] = [(a - f * b) % p for a, b in zip(M[r], M[rk])]
        pivs.append(c); rk += 1
    basis = []
    for f in [c for c in range(n) if c not in pivs]:
        v = [0] * n; v[f] = 1
        for i, c in enumerate(pivs): v[c] = (-M[i][f]) % p
        basis.append(v)
    return basis

def betti(Rs, n, p):
    """Rs: list of constraint matrices (rows over F_p^n). Returns Betti numbers of the arrangement complex."""
    m = len(Rs)
    subsets = [U for k in range(m + 1) for U in itertools.combinations(range(m), k)]
    bases = {U: kernel([row for i in U for row in Rs[i]], n, p) for U in subsets}
    # coordinates: chain = Σ_U coefficients over basis of A_U; boundary U -> U\{u_t} with sign (-1)^t, inclusion A_U ⊆ A_{U\u}
    def boundary_matrix(k):
        src = [U for U in subsets if len(U) == k]; tgt = [U for U in subsets if len(U) == k - 1]
        cols = []
        for U in src:
            for b in bases[U]:
                col = []
                for T in tgt:
                    if set(T) <= set(U):
                        t = [u for u in U if u not in T][0]; s = (-1) ** U.index(t)
                        col += [(s * x) % p for x in b]  # ambient coordinates of the image in A_T ⊆ F^n
                    else:
                        col += [0] * n
                cols.append(col)
        return cols  # list of columns
    dims = [sum(len(bases[U]) for U in subsets if len(U) == k) for k in range(m + 1)]
    ranks = [0] * (m + 2)
    for k in range(1, m + 1):
        cols = boundary_matrix(k)
        ranks[k] = rank(cols, p) if cols else 0
    return [dims[k] - ranks[k] - ranks[k + 1] for k in range(m + 1)]

def kron_left(R, n_dim, p_dim):   # R ⊗ I_p acting on n*p vectors indexed (a, b) -> a*p_dim + b
    return [[R[i][a] * (b == bb) for a in range(n_dim) for b in range(p_dim)] for i in range(len(R)) for bb in range(p_dim)]

def kron_right(S, n_dim, pd):  # I_n ⊗ S
    return [[(a == aa) * S[j][b] for a in range(n_dim) for b in range(pd)] for aa in range(n_dim) for j in range(len(S))]

def convolve(x, y):
    out = [0] * (len(x) + len(y) - 1)
    for i, a in enumerate(x):
        for j, b in enumerate(y): out[i + j] += a * b
    return out

def rand_arr(m, n, p, rng):
    return [[[rng.randrange(p) for _ in range(n)] for _ in range(rng.randrange(0, 3))] for _ in range(m)]

if __name__ == "__main__":
    rng = random.Random(1)
    fails = 0
    for p in (2, 3):
        for trial in range(60):
            m1, m2 = rng.randrange(0, 3), rng.randrange(0, 3)
            n1, n2 = rng.randrange(1, 3), rng.randrange(1, 3)
            A, B = rand_arr(m1, n1, p, rng), rand_arr(m2, n2, p, rng)
            prod = [kron_left(R, n1, n2) for R in A] + [kron_right(S, n1, n2) for S in B]
            lhs = betti(prod, n1 * n2, p); rhs = convolve(betti(A, n1, p), betti(B, n2, p))
            if lhs != rhs: fails += 1; print("FAIL", p, A, B, lhs, rhs)
    print("product Künneth trials: fails =", fails)
    # F_2^3 counterexample: ker x1, ker x2, ker x3, <e1+e2> = ker(x3) ∩ ker(x1+x2)
    cex = [[[1, 0, 0]], [[0, 1, 0]], [[0, 0, 1]], [[0, 0, 1], [1, 1, 0]]]
    print("F2^3 counterexample Betti numbers:", betti(cex, 3, 2))
    # distributivity defect: L ∩ (A1 + A2) vs (L ∩ A1) + (L ∩ A2), L = <e1+e2>, A1 = ker x1, A2 = ker x2
    def span_dim(vs, p=2): return rank(vs, p) if vs else 0
    A1, A2, L = kernel([[1,0,0]],3,2), kernel([[0,1,0]],3,2), kernel([[0,0,1],[1,1,0]],3,2)
    dim_sum = span_dim(A1 + A2); dim_L_cap_sum = span_dim(L) + dim_sum - span_dim(L + A1 + A2)
    LA1 = span_dim(L) + span_dim(A1) - span_dim(L + A1); LA2 = span_dim(L) + span_dim(A2) - span_dim(L + A2)
    print("dim L∩(A1+A2) =", dim_L_cap_sum, "; dim (L∩A1)+(L∩A2) <=", LA1 + LA2)

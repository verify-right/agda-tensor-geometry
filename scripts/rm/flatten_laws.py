#!/usr/bin/env python3
"""Flattening laws behind the group-by-site rank price (exact rational arithmetic).

For G a set of legs of T:  flat_G(T)[i_G, j_rest] = T[merge(i_G, j_rest)].
  (i)   flat_G(act(As, T)) = (kron_{k in G} A_k) . flat_G(T) . (kron_{k not in G} A_k)^T   (so rank is monotone)
  (ii)  flat_G(kron(S, T)) = flat_G(S) (x) flat_G(T) up to row and column permutation       (rank multiplies, S,T != 0)
  (iii) rk flat_G(<N> (x) T) = rk(flat_G <N>) * rk flat_G(T) <= N * rk flat_G(T)
  (iv)  adjoining a leg of dimension 1 outside G leaves flat_G unchanged up to reindexing
Run: python3 flatten_laws.py"""
import itertools, random, sys
from fractions import Fraction
import os
# reuse the definitions of site_rank_price.py (everything before its test section)
_src = open(os.path.join(os.path.dirname(__file__), 'site_rank_price.py')).read()
exec(_src.split("fails = []")[0])
def rand_mat(r, c): return [[Fraction(random.randint(-2, 2)) for _ in range(c)] for _ in range(r)]

def matmul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

def leg_kron(Ms, legs, shape_out, shape_in):
    """Kronecker product (row-major over the listed legs) of the leg maps."""
    rows = list(itertools.product(*[range(shape_out[k]) for k in legs]))
    cols = list(itertools.product(*[range(shape_in[k]) for k in legs]))
    def ent(r, c):
        p = Fraction(1)
        for k, x, y in zip(legs, r, c): p *= Ms[k][x][y]
        return p
    return [[ent(r, c) for c in cols] for r in rows]

random.seed(3); fails = 0
def check(name, ok):
    global fails
    if not ok: fails += 1; print("FAIL", name)
for _ in range(60):
    n = random.randint(1, 4)
    shape = [random.randint(1, 3) for _ in range(n)]
    T = rand_tensor(shape)
    G = [k for k in range(n) if random.random() < .5]
    Rr = [k for k in range(n) if k not in G]
    out = [random.randint(1, 3) for _ in range(n)]
    Ms = [rand_mat(out[k], shape[k]) for k in range(n)]
    S = act(T, Ms)
    L = leg_kron(Ms, G, out, shape); Rm = leg_kron(Ms, Rr, out, shape)
    RT = [list(c) for c in zip(*Rm)]
    check("(i)", flat(S, G) == matmul(matmul(L, flat(T, G)), RT))
    # (ii)
    shape2 = [random.randint(1, 2) for _ in range(n)]
    U = rand_tensor(shape2)
    if n <= 3 and not is_zero(T) and not is_zero(U) and all(a*b <= 4 for a, b in zip(shape, shape2)):
        K = kron(T, U)
        check("(ii)", rank(flat(K, G)) == rank(flat(T, G))*rank(flat(U, G)))
    # (iii)
    N = random.randint(1, 3)
    if n <= 3 and all(d <= 2 for d in shape) and not is_zero(T) and N**n <= 9:
        C = copy(T, N)
        check("(iii)", rank(flat(C, G)) <= N*rank(flat(T, G)))
    # (iv)
    T1 = (tuple(shape)+(1,), {i+(0,): v for i, v in T[1].items()})
    check("(iv)", flat(T1, G) == flat(T, G))
print("fails", fails); sys.exit(1 if fails else 0)

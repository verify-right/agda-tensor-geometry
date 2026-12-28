"""Product of two flattening ranks is multiplicative and monotone under plain restriction,
but violates the entrywise-sum bound  F(sum of N terms) <= max F(term) * N^rate  of every
asymptotically monotone functional (abc-lean New/Seed/Tensor/Functional.lean, apply_sum_le).

Legs 0,1,2,3.  b1 = wire(0,3), b2 = wire(0,1) (identity of size m on the two legs, a single
index on the other legs).  a = b1 + b2 (entrywise).  Cuts c1 = {0,1}|{2,3}, c2 = {1,2}|{0,3}.
G = rank_c1 * rank_c2.
"""
import numpy as np, itertools

def build(m):
    # index sets: leg0 m, leg1 m, leg2 1, leg3 m
    b1 = np.zeros((m, m, 1, m)); b2 = np.zeros((m, m, 1, m))
    for i in range(m):
        b1[i, 0, 0, i] = 1      # wire(0,3), leg 1 fixed at 0
        b2[i, i, 0, 0] = 1      # wire(0,1), leg 3 fixed at 0
    return b1, b2

def ghz(n, legs=4):
    g = np.zeros((n,) * legs)
    for i in range(n): g[(i,) * legs] = 1
    return g

def kron(a, b):
    # Kronecker product leg by leg
    out = np.einsum('abcd,efgh->aebfcgdh', a, b)
    s = out.shape
    return out.reshape(s[0]*s[1], s[2]*s[3], s[4]*s[5], s[6]*s[7])

def flat_rank(T, rows):
    cols = [i for i in range(4) if i not in rows]
    M = np.transpose(T, rows + cols).reshape(int(np.prod([T.shape[i] for i in rows])), -1)
    return np.linalg.matrix_rank(M)

def G(T): return flat_rank(T, [0, 1]) * flat_rank(T, [1, 2])

for m in range(2, 9):
    b1, b2 = build(m)
    g2 = ghz(2)
    a = b1 + b2
    bound = max(G(kron(b1, g2)), G(kron(b2, g2)))
    print(f"m={m}  G(a)={G(a)}  max G(b_i + ghz2)={bound}  violates={G(a) > bound}")

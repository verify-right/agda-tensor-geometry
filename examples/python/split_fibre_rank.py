"""Refining a leg of dimension 4 into legs 2 x 2 (k = 2*i + j).

T has legs (4, 3); split(T)[i][j][x] = T[2*i+j][x].
Cuts of split(T) that keep legs 0,1 on the same side have the rank of the cut of T
(Arithmetic.TensorFlatteningSplit.rk-split).  A cut that separates them can change the rank.
"""
from fractions import Fraction

def rank(M):
    M = [[Fraction(x) for x in r] for r in M]; rk = 0
    for c in range(len(M[0]) if M else 0):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]; M[r] = [a - f*b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk

# T[k][x] = 1 iff k == x  (rank 3 across {leg0 | leg1}; k = 3 is a zero row)
T = [[1 if k == x else 0 for x in range(3)] for k in range(4)]
S = lambda i, j, x: T[2*i + j][x]

rows_same = [[S(i, j, x) for x in range(3)] for i in range(2) for j in range(2)]   # {0,1 | 2}
rows_01 = [[S(i, j, x) for j in range(2) for x in range(3)] for i in range(2)]     # {0 | 1,2}
print("rank T across {4 | 3}            =", rank(T))
print("rank split(T) across {0,1 | 2}   =", rank(rows_same), "(equal, rk-split)")
print("rank split(T) across {0 | 1,2}   =", rank(rows_01), "(separating cut: differs)")
assert rank(T) == rank(rows_same) == 3 and rank(rows_01) == 2

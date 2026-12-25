"""Exact check of BC-7: for an integer n x r matrix B, G = B^T B, d = det G, Q = B adj(G) B^T.
Checked: G adj(G) = d I, Q^2 = d Q  (any B; ring-level, proved in Agda),
and, for B of full column rank (d != 0): Q symmetric, Q B = d B (BC-8 statements)."""
import itertools, random
from fractions import Fraction

def minor(M, i, j): return [r[:j] + r[j+1:] for k, r in enumerate(M) if k != i]
def det(M):
    n = len(M)
    if n == 0: return 1
    return sum((-1) ** j * M[0][j] * det(minor(M, 0, j)) for j in range(n))
def adj(M):
    n = len(M)
    if n == 0: return []
    return [[(-1) ** (i + j) * det(minor(M, j, i)) for j in range(n)] for i in range(n)]
def mul(A, B): return [[sum(a * b for a, b in zip(r, c)) for c in zip(*B)] for r in A]
def T(A): return [list(c) for c in zip(*A)]

random.seed(7)
for _ in range(300):
    n, r = random.randint(1, 5), random.randint(0, 3)
    B = [[random.randint(-3, 3) for _ in range(r)] for _ in range(n)]
    if r == 0:
        continue
    G = mul(T(B), B); d = det(G); aG = adj(G)
    assert mul(G, aG) == [[d if i == j else 0 for j in range(r)] for i in range(r)]
    Q = mul(mul(B, aG), T(B))
    assert mul(Q, Q) == [[d * x for x in row] for row in Q]
    assert Q == T(Q) and mul(Q, B) == [[d * x for x in row] for row in B]
print("BC-7 ok")

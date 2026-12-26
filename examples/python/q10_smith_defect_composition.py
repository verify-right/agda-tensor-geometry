# Candidate composition laws for the Smith loss at level k (SmithDefect), p = 2.
# K_k(A) = sum_i min(k, v_i) over the n Smith exponents of A (n = columns; missing/zero pivots count as infinity),
#        = log_p #{x in (Z/p^k)^n : A x = 0}.   loss_k(A) = same sum over the nonzero pivots only.
import itertools, random
from math import gcd
p, k = 2, 3
def val(x):
    if x == 0: return None
    v = 0
    while x % p == 0: x //= p; v += 1
    return v
class Matrix(list):  # list of rows
    def __init__(s, m, n, f): super().__init__([[f(i, j) for j in range(n)] for i in range(m)]); s.shape = (m, n)
    def __mul__(s, o): return Matrix(s.shape[0], o.shape[1], lambda i, j: sum(s[i][t] * o[t][j] for t in range(s.shape[1])))
    def tolist(s): return [list(r) for r in s]
def det(M):
    if len(M) == 1: return M[0][0]
    return sum((-1) ** j * M[0][j] * det([r[:j] + r[j+1:] for r in M[1:]]) for j in range(len(M)))
def exps(A):  # exponents of d_j / d_{j-1}, d_j = gcd of j-minors, up to the rank
    m, n = A.shape; prev = 0; out = []
    for j in range(1, min(m, n) + 1):
        g = 0
        for R in itertools.combinations(range(m), j):
            for C in itertools.combinations(range(n), j):
                g = gcd(g, det([[A[r][c] for c in C] for r in R]))
        if g == 0: break
        out.append(val(g) - (val(prev) if prev else 0)); prev = g
    return out
def K(A):
    e = exps(A); n = A.shape[1]
    return sum(min(k, v) for v in e) + (n - len(e)) * k
def loss(A): return sum(min(k, v) for v in exps(A))
random.seed(1)
bad_K = bad_loss = 0; ex = None
for _ in range(3000):
    m, n, l = (random.randint(1, 3) for _ in range(3))
    A = Matrix(m, n, lambda i, j: random.choice([0, 1, 2, 3, 4, 6, 8]))
    B = Matrix(n, l, lambda i, j: random.choice([0, 1, 2, 3, 4, 6, 8]))
    if K(A * B) > K(B) + K(A): bad_K += 1
    if loss(A * B) > loss(A) + loss(B) and ex is None: ex = (A.tolist(), B.tolist())
    if loss(A * B) > loss(A) + loss(B): bad_loss += 1
print("K_k(AB) <= K_k(B)+K_k(A) violations:", bad_K)
print("loss_k(AB) <= loss_k(A)+loss_k(B) violations:", bad_loss, "example:", ex)

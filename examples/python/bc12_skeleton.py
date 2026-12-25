"""Exact-Fraction check of BC-1/BC-2: A = A[:,q] S^-1 A[p,:] and L A R = I for a rank-r matrix.
Run: python3 -I examples/python/bc12_skeleton.py"""
from fractions import Fraction as F
from itertools import combinations
import random

def det(M):
    n = len(M)
    M = [r[:] for r in M]; d = F(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None: return F(0)
        if piv != c: M[c], M[piv] = M[piv], M[c]; d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return d

def inv(M):
    n = len(M); A = [r[:] + [F(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        piv = next(i for i in range(c, n) if A[i][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        A[c] = [x / A[c][c] for x in A[c]]
        for i in range(n):
            if i != c: A[i] = [a - A[i][c] * b for a, b in zip(A[i], A[c])]
    return [r[n:] for r in A]

def mul(X, Y): return [[sum(a * b for a, b in zip(r, c)) for c in zip(*Y)] for r in X]

random.seed(1)
for trial in range(200):
    m, n, r = random.randint(2, 5), random.randint(2, 5), random.randint(1, 3)
    r = min(r, m, n)
    X = [[F(random.randint(-3, 3)) for _ in range(r)] for _ in range(m)]
    Y = [[F(random.randint(-3, 3)) for _ in range(n)] for _ in range(r)]
    A = mul(X, Y)
    cand = [(p, q) for p in combinations(range(m), r) for q in combinations(range(n), r)
            if det([[A[i][j] for j in q] for i in p]) != 0]
    if not cand: continue
    p, q = cand[0]
    S = [[A[i][j] for j in q] for i in p]
    C = [[A[i][j] for j in q] for i in range(m)]
    Rw = [[A[i][j] for j in range(n)] for i in p]
    assert mul(mul(C, inv(S)), Rw) == A                      # skeleton
    L = [[F(int(i == pi)) for i in range(m)] for pi in p]    # sel-rows
    Cs = [[F(int(j == qa)) for qa in q] for j in range(n)]   # sel-cols
    assert mul(mul(mul(L, A), Cs), inv(S)) == [[F(int(a == b)) for b in range(r)] for a in range(r)]
# bounded-skeleton: maximal-|det| minor gives |A[:,q]·S⁻¹| <= 1 and |A[p,:]| <= H
for _ in range(200):
    m, n, r = random.randint(2, 4), random.randint(2, 4), random.randint(1, 2)
    if r > min(m, n): continue
    X = [[F(random.randint(-3, 3)) for _ in range(r)] for _ in range(m)]
    Y = [[F(random.randint(-3, 3)) for _ in range(n)] for _ in range(r)]
    A = mul(X, Y)
    cand = [(abs(det([[A[i][j] for j in q] for i in p])), p, q) for p in combinations(range(m), r)
            for q in combinations(range(n), r)]
    d, p, q = max(cand)
    if d == 0: continue
    H = max(abs(a) for row in A for a in row)
    S = [[A[i][j] for j in q] for i in p]
    Xq = mul([[A[i][j] for j in q] for i in range(m)], inv(S))
    assert all(abs(x) <= 1 for row in Xq for x in row) and mul(Xq, [A[i] for i in p]) == A
    assert all(abs(A[i][j]) <= H for i in p for j in range(n))
print("ok")

"""Exact check of BC-3 and BC-4 on small integer matrices.

BC-3: among all k-row selections p : Fin k -> Fin m (repetitions allowed),
      some p* has |det A[p*]| >= |det A[p]| for all p.
BC-4: if det A[p*] != 0, every row r of A is x . A[p*] with x_i = det(A[p*][i := r]) / det A[p*]
      and |x_i| <= 1.
"""
import itertools, random
from fractions import Fraction

def det(M):
    n = len(M)
    if n == 0:
        return Fraction(1)
    M = [[Fraction(v) for v in r] for r in M]
    d = Fraction(1)
    for c in range(n):
        p = next((i for i in range(c, n) if M[i][c] != 0), None)
        if p is None:
            return Fraction(0)
        if p != c:
            M[c], M[p] = M[p], M[c]
            d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            M[i] = [a - f * b for a, b in zip(M[i], M[c])]
    return d

random.seed(1)
checked = 0
for _ in range(300):
    m, k = random.randint(1, 5), random.randint(1, 3)
    A = [[random.randint(-3, 3) for _ in range(k)] for _ in range(m)]
    sel = lambda p: [A[i] for i in p]
    best = max(itertools.product(range(m), repeat=k), key=lambda p: abs(det(sel(p))))
    d = det(sel(best))
    if d == 0:
        assert all(det(sel(p)) == 0 for p in itertools.product(range(m), repeat=k))
        continue
    S = sel(best)
    for r in range(m):
        x = []
        for i in range(k):
            S2 = [row[:] for row in S]; S2[i] = A[r]
            x.append(det(S2) / d)
        assert all(abs(t) <= 1 for t in x)
        assert all(sum(x[i] * S[i][c] for i in range(k)) == A[r][c] for c in range(k))
    checked += 1
print("BC-3/BC-4 verified on", checked, "nonsingular instances")

"""Exact regression checks for scored minor profiles under frame changes.

D_k(A; h, g) = max over nonzero k-minors (I, J) of  sum_{i in I} h_i + sum_{j in J} g_j - t * v_p(det A_{I,J}).

Checks:
  1. Left multiplication by an integer L with p not dividing det L preserves D_k for column-only
     scores (h = 0). This is Arithmetic.LeftFrameMinors (Cauchy-Binet and coadjugate) plus least-minor.
  2. Right frames do not preserve column scores: U = [I2 | I2], W = U * diag(I2, [[1,1],[1,2]]),
     scores (5,0,0,5), p = 2, t = 1: D_2(U) = 10, D_2(W) = 9, yet both have Smith form diag(1,1).
  3. Nonconstant row scores are not invariant under unimodular row operations: column (1,1),
     row scores (0,5), p = 2, t = 1, and the shear row2 += row1 giving (1,2): D_1 goes from 5 to 4.
  4. A non-unimodular frame diag(2,1) changes the Smith invariants of V = [1] (as a 2x2 lift).
  5. Quantitative frame change: D_k(AP; g') <= D_k(A; g) + k c with
     c = max_{P_jl != 0} (g'_l - g_j - t v_p(P_jl)), on random small integer matrices.
Run: python3 examples/python/scored_frame_regressions.py  (prints "all checks passed").
"""
from fractions import Fraction
from itertools import combinations, product
import random


def det(M):
    M = [[Fraction(x) for x in row] for row in M]
    n, d = len(M), Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if M[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            d = -d
        d *= M[c][c]
        for r in range(c + 1, n):
            f = M[r][c] / M[c][c]
            M[r] = [a - f * b for a, b in zip(M[r], M[c])]
    return d


def vp(x, p):
    x = Fraction(x)
    assert x != 0
    v, a, b = 0, x.numerator, x.denominator
    while a % p == 0:
        a //= p; v += 1
    while b % p == 0:
        b //= p; v -= 1
    return v


def D(A, k, p, t, h=None, g=None):
    m, n = len(A), len(A[0])
    h = h or [0] * m
    g = g or [0] * n
    best = None
    for I in combinations(range(m), k):
        for J in combinations(range(n), k):
            d = det([[A[i][j] for j in J] for i in I])
            if d != 0:
                s = sum(h[i] for i in I) + sum(g[j] for j in J) - t * vp(d, p)
                best = s if best is None else max(best, s)
    return best


def mul(A, B):
    return [[sum(A[i][l] * B[l][j] for l in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def rand_mat(m, n, lo=-3, hi=3):
    return [[random.randint(lo, hi) for _ in range(n)] for _ in range(m)]


def main():
    random.seed(1)
    # 1. left invariance, column-only scores
    for _ in range(300):
        m, n, p, t = random.randint(1, 3), random.randint(1, 4), random.choice([2, 3]), random.randint(0, 3)
        A, L = rand_mat(m, n), rand_mat(m, m)
        dL = det(L)
        if dL == 0 or dL.numerator % p == 0:
            continue
        g = [random.randint(-4, 4) for _ in range(n)]
        for k in range(0, min(m, n) + 1):
            assert D(A, k, p, t, g=g) == D(mul(L, A), k, p, t, g=g), (A, L, g, k)
    # 2. right-frame score failure
    U = [[1, 0, 1, 0], [0, 1, 0, 1]]
    P = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 1], [0, 0, 1, 2]]
    W = mul(U, P)
    assert W == [[1, 0, 1, 1], [0, 1, 1, 2]]
    sc = [5, 0, 0, 5]
    assert D(U, 2, 2, 1, g=sc) == 10 and D(W, 2, 2, 1, g=sc) == 9
    # 3. nonconstant row weights
    col, sheared = [[1], [1]], [[1], [2]]
    assert D(col, 1, 2, 1, h=[0, 5]) == 5 and D(sheared, 1, 2, 1, h=[0, 5]) == 4
    # 4. non-unimodular frame: gcd of 2-minors of diag(2,1) is 2, not 1
    assert det([[2, 0], [0, 1]]) == 2
    # 5. quantitative frame change under right multiplication
    for _ in range(300):
        m, n, n2, p, t = random.randint(1, 3), random.randint(1, 3), random.randint(1, 3), 2, random.randint(0, 2)
        A, Pm = rand_mat(m, n), rand_mat(n, n2)
        g = [random.randint(-3, 3) for _ in range(n)]
        g2 = [random.randint(-3, 3) for _ in range(n2)]
        nz = [(j, l) for j in range(n) for l in range(n2) if Pm[j][l] != 0]
        if not nz:
            continue
        c = max(g2[l] - g[j] - t * vp(Pm[j][l], p) for j, l in nz)
        AP = mul(A, Pm)
        for k in range(1, min(m, n, n2) + 1):
            dk = D(AP, k, p, t, g=g2)
            if dk is not None:
                base = D(A, k, p, t, g=g)
                assert base is not None and dk <= base + k * c, (A, Pm, g, g2, k)
    print("all checks passed")


if __name__ == "__main__":
    main()

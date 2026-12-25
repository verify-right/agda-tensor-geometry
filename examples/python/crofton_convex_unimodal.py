"""Convex position => cyclic values <m,p_i> split as Asc then Desc after rotating to a minimum vertex.
Exact rationals.  Tests (1) every m (weak chains, ties allowed), (2) the sector-interior case: m not
perpendicular to any chord p_i-p_j, where all values are distinct and the split is strict,
(3) the valley-free form used in the Agda proof: with a the minimum, no i<j<l with f_i > f_j < f_l,
(4) the 4-point identity A234 q1 + A124 q3 = A134 q2 + A123 q4 for convex quadrilaterals."""
from fractions import Fraction as F
import random, itertools

def cross3(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
def dot(m, p): return m[0]*p[0] + m[1]*p[1]

def hull_ccw(pts):                     # strictly convex ccw hull (Andrew monotone chain)
    pts = sorted(set(pts))
    def half(P):
        h = []
        for p in P:
            while len(h) >= 2 and cross3(h[-2], h[-1], p) <= 0: h.pop()
            h.append(p)
        return h[:-1]
    return half(pts) + half(pts[::-1])

def strictly_convex(P):
    n = len(P)
    return all(cross3(P[i], P[j], P[k]) > 0 for i, j, k in itertools.combinations(range(n), 3))

def split_ok(f, strict):
    k = f.index(min(f)); g = f[k:] + f[:k]; n = len(g)
    t = max(range(n), key=lambda i: g[i])
    asc = all(g[i] <= g[i+1] for i in range(t)); desc = all(g[i] >= g[i+1] for i in range(t, n-1))
    if strict: asc = asc and all(g[i] < g[i+1] for i in range(t)) and all(g[i] > g[i+1] for i in range(t, n-1))
    return asc and desc

def valley_free(g):                     # g[0] = min; no i<j<l with g_i > g_j < g_l
    n = len(g)
    return not any(g[i] > g[j] < g[l] for i in range(1, n) for j in range(i+1, n) for l in range(j+1, n))

random.seed(1); fails = 0; tie_seen = 0; total = 0
for _ in range(400):
    P = hull_ccw([(F(random.randint(-9, 9)), F(random.randint(-9, 9))) for _ in range(random.randint(3, 9))])
    if len(P) < 3: continue
    assert strictly_convex(P)
    chords = [(P[i][0]-P[j][0], P[i][1]-P[j][1]) for i in range(len(P)) for j in range(i)]
    for _ in range(40):
        m = (F(random.randint(-9, 9), random.randint(1, 5)), F(random.randint(-9, 9), random.randint(1, 5)))
        if m == (0, 0): continue
        f = [dot(m, p) for p in P]; total += 1
        generic = all(dot(m, c) != 0 for c in chords)
        if not generic: tie_seen += 1
        fails += not split_ok(f, False)               # (1) weak, all m
        if generic:
            fails += not split_ok(f, True)            # (2) strict
            k = f.index(min(f)); fails += not valley_free(f[k:] + f[:k])   # (3)
    for q in itertools.combinations(P, 4):            # (4) convex quadrilateral identity
        q1, q2, q3, q4 = q
        A = lambda a, b, c: cross3(a, b, c)
        lhs = tuple(A(q2, q3, q4)*q1[i] + A(q1, q2, q4)*q3[i] for i in range(2))
        rhs = tuple(A(q1, q3, q4)*q2[i] + A(q1, q2, q3)*q4[i] for i in range(2))
        fails += lhs != rhs or A(q2, q3, q4) + A(q1, q2, q4) != A(q1, q3, q4) + A(q1, q2, q3)
print(f"cases={total} with-ties={tie_seen} failures={fails}")

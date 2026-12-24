# Per-instance calibration for the Euclidean list width.
# For a finite set T of unit directions, find weights c_u >= 0 on a direction set D with
#     sum_{u in D} c_u |<u,t>| = 1   for every t in T          (kappa = 1: half perimeter).
# Then wDir D = wL on every polygon whose edges point along T (Arithmetic.EuclideanDirections).
# T = edge directions of the four hulls of one Pair instance: C, x:C, y:C, x:y:C.
# Part A: random integer points, unit directions are irrational -> floats (scipy LP).
# Part B: rational unit directions (Pythagorean), D = T, exact Fractions.
# Part C: the same system with D = T alone (square matrix |<t_i,t_j>|), floats.
import random, math, itertools, sys
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def hull(P):
    P = sorted(set(P))
    if len(P) <= 2: return P
    cr = lambda o, a, b: (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    lo = []; up = []
    for p in P:
        while len(lo) >= 2 and cr(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(P):
        while len(up) >= 2 and cr(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]

def edge_dirs(H):
    """unit directions of hull edges, up to sign (|<u,t>| is sign invariant)"""
    out = set()
    n = len(H)
    for i in range(n if n > 2 else 1):
        a, b = H[i], H[(i+1) % n]
        if a == b: continue
        d = (b[0]-a[0], b[1]-a[1]); g = math.gcd(abs(d[0]), abs(d[1]))
        d = (d[0]//g, d[1]//g)
        if d < (0, 0): d = (-d[0], -d[1])
        out.add(d)
    return out

def unit(d): n = math.hypot(*d); return (d[0]/n, d[1]/n)

def lp_feasible(T, D):
    """exists c >= 0 with sum_u c_u |<u,t>| = 1 for all t in T ?  returns (ok, c)"""
    M = np.array([[abs(u[0]*t[0]+u[1]*t[1]) for u in D] for t in T])
    r = linprog(np.zeros(len(D)), A_eq=M, b_eq=np.ones(len(T)), bounds=(0, None), method='highs')
    return r.status == 0, r.x

def grid(n): return [(math.cos(math.pi*k/n), math.sin(math.pi*k/n)) for k in range(n)]

random.seed(7)
stats = dict(inst=0, sq_solvable=0, sq_positive=0, lp_T=0, lp_T_grid=0)
worst_neg = 0.0
for trial in range(400):
    R = random.choice([2, 3, 5, 8]); k = random.randint(3, 7)
    pts = [(random.randint(-R, R), random.randint(-R, R)) for _ in range(k)]
    x, y, C = pts[0], pts[1], pts[2:]
    T = set()
    for L in (C, [x]+C, [y]+C, [x, y]+C): T |= edge_dirs(hull(L))
    T = [unit(d) for d in sorted(T)]
    if len(T) < 2: continue
    stats['inst'] += 1
    # (C) D = T, square system
    M = np.array([[abs(s[0]*t[0]+s[1]*t[1]) for s in T] for t in T])
    try:
        c = np.linalg.solve(M, np.ones(len(T))); stats['sq_solvable'] += 1
        if c.min() >= -1e-12: stats['sq_positive'] += 1
        worst_neg = min(worst_neg, c.min())
    except np.linalg.LinAlgError: pass
    stats['lp_T'] += lp_feasible(T, T)[0]
    stats['lp_T_grid'] += lp_feasible(T, T + grid(24))[0]
print("A/C: random integer point sets (floats)", stats, "most negative square-solve weight", round(worst_neg, 4))

# B: exact, rational unit directions. Pythagorean primitive triples (a,b,c), directions (a/c,b/c),(b/c,a/c) and signs.
def pyth(lim):
    out = []
    for m in range(2, lim):
        for n in range(1, m):
            if (m-n) % 2 and math.gcd(m, n) == 1:
                a, b, c = m*m-n*n, 2*m*n, m*m+n*n
                out += [(F(a, c), F(b, c)), (F(b, c), F(a, c)), (F(-a, c), F(b, c)), (F(-b, c), F(a, c))]
    return out
AX = [(F(1), F(0)), (F(0), F(1))]
ALL = AX + pyth(6)
def solve_exact(A, b):
    n = len(A); M = [r[:] + [b[i]] for i, r in enumerate(A)]
    for i in range(n):
        p = next((r for r in range(i, n) if M[r][i] != 0), None)
        if p is None: return None
        M[i], M[p] = M[p], M[i]
        for r in range(n):
            if r != i and M[r][i] != 0:
                f = M[r][i]/M[i][i]; M[r] = [a-f*bb for a, bb in zip(M[r], M[i])]
    return [M[i][n]/M[i][i] for i in range(n)]
random.seed(11)
res = dict(subsets=0, solvable=0, positive=0, lp_pyth_pool=0)
examples = []
for trial in range(300):
    n = random.randint(2, 7)
    T = random.sample(ALL, n)
    A = [[abs(s[0]*t[0]+s[1]*t[1]) for s in T] for t in T]
    res['subsets'] += 1
    c = solve_exact(A, [F(1)]*n)
    if c is not None:
        res['solvable'] += 1
        if all(ci >= 0 for ci in c): res['positive'] += 1
        elif len(examples) < 2: examples.append((T, c))
    # larger rational pool D = ALL (exact check by float LP; weights then rationalisable by exact simplex)
    res['lp_pyth_pool'] += lp_feasible([(float(a), float(b)) for a, b in T], [(float(a), float(b)) for a, b in ALL])[0]
print("B: rational unit directions, exact Fractions, D = T:", res)
for T, c in examples: print("  negative-weight example, T =", [(str(a), str(b)) for a, b in T], "c =", [str(ci) for ci in c])
# sanity: the repository instance T6/D6
T6 = AX + [(F(3,5),F(4,5)), (F(-4,5),F(3,5)), (F(4,5),F(3,5)), (F(-3,5),F(4,5))]
D6 = [F(1,3), F(1,3)] + [F(5,21)]*4
print("T6/D6 residuals:", [sum(c*abs(u[0]*t[0]+u[1]*t[1]) for u, c in zip(T6, D6)) for t in T6])

# D: failures of T + 24-grid; retry with finer grids (does feasibility become universal?)
random.seed(7)
fails = {24: 0, 96: 0, 384: 0}; tot = 0
for trial in range(400):
    R = random.choice([2, 3, 5, 8]); k = random.randint(3, 7)
    pts = [(random.randint(-R, R), random.randint(-R, R)) for _ in range(k)]
    x, y, C = pts[0], pts[1], pts[2:]
    T = set()
    for L in (C, [x]+C, [y]+C, [x, y]+C): T |= edge_dirs(hull(L))
    T = [unit(d) for d in sorted(T)]
    if len(T) < 2: continue
    tot += 1
    for g in fails: fails[g] += not lp_feasible(T, T + grid(g))[0]
print("D: infeasible instances out of", tot, "for D = T + uniform grid of g directions:", fails)

# E: rational directions u (primitive integer vectors, not normalised) with weights c_u in Rad:
#     sum_u c_u |<u,e>| = ||e||   for every edge vector e of the four hulls.
# The matrix |<u,e>| is rational; only the right-hand side ||e|| is irrational, so a basic solution is a
# Q-linear combination of the norms ||e_i||, and its sign is decided in Rad. Tested here with floats.
def prim(N):
    return [(a, b) for a in range(-N, N+1) for b in range(0, N+1)
            if (b > 0 or a > 0) and math.gcd(abs(a), b) == 1]
def lp_rat(E, U):
    M = np.array([[abs(u[0]*e[0]+u[1]*e[1]) for u in U] for e in E], dtype=float)
    rhs = np.array([math.hypot(*e) for e in E])
    r = linprog(np.zeros(len(U)), A_eq=M, b_eq=rhs, bounds=(0, None), method='highs')
    return r.status == 0
random.seed(7); tot = 0; bad = {4: 0, 8: 0, 16: 0}
for trial in range(400):
    R = random.choice([2, 3, 5, 8]); k = random.randint(3, 7)
    pts = [(random.randint(-R, R), random.randint(-R, R)) for _ in range(k)]
    x, y, C = pts[0], pts[1], pts[2:]
    E = set()
    for L in (C, [x]+C, [y]+C, [x, y]+C): E |= edge_dirs(hull(L))   # primitive integer edge vectors
    E = sorted(E)
    if len(E) < 2: continue
    tot += 1
    for N in bad: bad[N] += not lp_rat(E, prim(N))
print("E: rational directions, weights in Rad; infeasible instances out of", tot, "for primitive vectors with coordinates <= N:", bad)

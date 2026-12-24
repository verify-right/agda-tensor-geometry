# Calibration-certificate supplier for the Euclidean list width (research script, floats).
#
# Problem. Given the edge vectors E (primitive integer vectors up to sign) of the four hulls of one Pair
# instance, find directions u in D and weights c_u >= 0 with  sum_u c_u |<u,e>| = ||e||  for all e in E.
#
# Experiments
#  1. Rational primitive directions, coordinates <= N (LP feasibility), N = 4,8,16,32, with and without E in D.
#  2. Square system D = E (unit vectors): failure statistics by number m of edge directions.
#  3. Explicit "cell-midpoint" formula (exact Crofton quadrature): with unit normals a_1..a_m of the edges
#     sorted by angle in [0,pi) and a_{m+1} = -a_1, take directions u_j = a_j + a_{j+1} and weights
#     c_j = tan(h_j)/2 = (a_j x a_{j+1}) / (2 (1 + a_j.a_{j+1})).  Directions and weights lie in K = Q(||e||).
#  4. Rational perturbation: replace each u_j by a rational vector round(Q u_j/|u_j|) and solve the square system
#     A c = r (A_ij = |<u_j,e_i>|); record the smallest Q with c > 0.
#  5. Exact check (Fractions) of the chord form of the cell formula for edges with rational norms:
#     c_j u_j = (1/2) R (a_{j+1} - a_j), R = rotation by -90 degrees, i.e. cab(e) = (1/2) sum_j |<R(a_{j+1}-a_j), e>| = ||e||.
# Run: python3 examples/python/euclid_calibration_supplier.py [instances]   (numpy, scipy)
import random, math, sys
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
    out = set(); n = len(H)
    for i in range(n if n > 2 else 1):
        a, b = H[i], H[(i+1) % n]
        if a == b: continue
        d = (b[0]-a[0], b[1]-a[1]); g = math.gcd(abs(d[0]), abs(d[1])); d = (d[0]//g, d[1]//g)
        if d < (0, 0): d = (-d[0], -d[1])
        out.add(d)
    return out

def instance(rng):
    R = rng.choice([2, 3, 5, 8, 20]); k = rng.randint(3, 8)
    pts = [(rng.randint(-R, R), rng.randint(-R, R)) for _ in range(k)]
    x, y, C = pts[0], pts[1], pts[2:]
    E = set()
    for L in (C, [x]+C, [y]+C, [x, y]+C): E |= edge_dirs(hull(L))
    return sorted(E)

def prim(N):
    return [(a, b) for a in range(-N, N+1) for b in range(0, N+1) if (b > 0 or a > 0) and math.gcd(abs(a), b) == 1]

def lp(E, U):
    M = np.array([[abs(u[0]*e[0]+u[1]*e[1]) for u in U] for e in E], dtype=float)
    rhs = np.array([math.hypot(*e) for e in E])
    r = linprog(np.zeros(len(U)), A_eq=M, b_eq=rhs, bounds=(0, None), method='highs')
    return r.status == 0

def cell_formula(E):
    m = len(E)
    if m == 1:
        e = E[0]; return [(e, 1/math.hypot(*e))]
    A = []
    for e in E:
        n = math.hypot(*e); a = (-e[1]/n, e[0]/n)
        if a[1] < 0 or (a[1] == 0 and a[0] < 0): a = (-a[0], -a[1])
        A.append(a)
    A.sort(key=lambda a: math.atan2(a[1], a[0]))
    A.append((-A[0][0], -A[0][1]))
    out = []
    for j in range(m):
        a, b = A[j], A[j+1]
        cross = a[0]*b[1]-a[1]*b[0]; dot = a[0]*b[0]+a[1]*b[1]
        out.append(((a[0]+b[0], a[1]+b[1]), cross/(2*(1+dot))))
    return out

def residual(E, D):
    return max(abs(sum(c*abs(u[0]*e[0]+u[1]*e[1]) for u, c in D) - math.hypot(*e)) for e in E)

if __name__ == "__main__":
    N_INST = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    rng = random.Random(2026)
    insts = [instance(rng) for _ in range(N_INST)]
    insts = [E for E in insts if E]
    print("instances:", len(insts), " m values:", sorted(set(len(E) for E in insts)))
    for N in (4, 8, 16, 32):
        U = prim(N)
        bad = sum(not lp(E, U) for E in insts); badx = sum(not lp(E, U + E) for E in insts)
        print(f"1. N={N:3d} |D|={len(U):5d}  infeasible: D=grid {bad}/{len(insts)}   D=grid+E {badx}/{len(insts)}")
    by_m = {}
    for E in insts:
        m = len(E); T = [(e[0]/math.hypot(*e), e[1]/math.hypot(*e)) for e in E]
        M = np.array([[abs(s[0]*e[0]+s[1]*e[1]) for s in T] for e in E])
        rhs = np.array([math.hypot(*e) for e in E])
        try:
            c = np.linalg.solve(M, rhs); ok = c.min() >= -1e-12
        except np.linalg.LinAlgError: ok = False
        t = by_m.setdefault(m, [0, 0]); t[0] += 1; t[1] += ok
    print("2. square D=E, positive solution by m:", {m: f"{v[1]}/{v[0]}" for m, v in sorted(by_m.items())})
    worst = 0; minc = 1e9; sizes = set()
    for E in insts:
        D = cell_formula(E); worst = max(worst, residual(E, D)); minc = min(minc, min(c for _, c in D)); sizes.add(len(D) - len(E))
    print(f"3. cell formula: max residual {worst:.2e}, min weight {minc:.3e}, |D|-m in {sizes}")
    need = {}; conds = []
    for E in insts:
        D = cell_formula(E); rhs = np.array([math.hypot(*e) for e in E]); found = None
        for Q in (4, 8, 16, 32, 64, 128, 256, 1024, 4096):
            U = []; okq = True
            for u, _ in D:
                n = math.hypot(*u); v = (round(Q*u[0]/n), round(Q*u[1]/n))
                if v == (0, 0): okq = False; break
                g = math.gcd(abs(v[0]), abs(v[1])); U.append((v[0]//g, v[1]//g))
            if not okq: continue
            M = np.array([[abs(u[0]*e[0]+u[1]*e[1]) for u in U] for e in E], dtype=float)
            try:
                c = np.linalg.solve(M, rhs)
                if c.min() > 0 and np.abs(M @ c - rhs).max() < 1e-8: found = Q; conds.append(np.linalg.cond(M)); break
            except np.linalg.LinAlgError: pass
        need[found] = need.get(found, 0) + 1
    print("4. rounded cell directions, minimal Q with square solution c > 0:", dict(sorted(need.items(), key=lambda t: (t[0] is None, t[0] or 0))))
    if conds: print(f"   cond(A): median {np.median(conds):.1f}, max {max(conds):.1f}")

    # 5. exact chord form (Pythagorean edges, norms rational)
    from fractions import Fraction as F
    def exact_check(E, norms):
        A = []
        for e, n in zip(E, norms):
            a = (F(-e[1], n), F(e[0], n))
            if a[1] < 0 or (a[1] == 0 and a[0] < 0): a = (-a[0], -a[1])
            A.append(a)
        A.sort(key=lambda a: math.atan2(a[1], a[0]))          # order by angle (cross-product sign in Agda)
        A.append((-A[0][0], -A[0][1]))
        W = [((A[j+1][1]-A[j][1])/2, -(A[j+1][0]-A[j][0])/2) for j in range(len(E))]   # (1/2) R (a_{j+1}-a_j)
        return [sum(abs(w[0]*e[0]+w[1]*e[1]) for w in W) - n for e, n in zip(E, norms)]
    pyth = [((3,4),5), ((4,3),5), ((1,0),1), ((0,1),1), ((5,12),13), ((12,5),13), ((8,15),17), ((20,21),29), ((3,-4),5), ((5,-12),13)]
    rng2 = random.Random(5); ok = 0; tot = 0
    for _ in range(200):
        S = rng2.sample(pyth, rng2.randint(1, 7))
        res = exact_check([s[0] for s in S], [s[1] for s in S]); tot += 1; ok += all(r == 0 for r in res)
    print(f"5. exact chord form: residual exactly 0 on {ok}/{tot} random Pythagorean edge sets")

"""Numerical check for the general-line allocation bound (G4, paper argument).

Claim tested (Arithmetic.AllocationBound.minor-bound generalised to d-dimensional lines):
  Lines: columns of an integer d x p matrix Lam whose d x d minors are all in {-1,0,1}
  and which contains the standard basis e_1..e_d.
  Frame row s uses coefficient row V[., col s] and line lin s; expanded column l = (j, a)
  has entry V[j][col s] * Lam[a][lin s].
  Claim: |det minor| <= prod_s sum_j |V[j][col s]|  for any k selected (col, lin) pairs and any k expanded columns.
Also checks: every square minor of Lam (all sizes) is in {-1,0,1} (needed for the block argument).
Run: python3 -I check_general_lines.py
"""
import itertools, random

def det(M):
    n = len(M)
    if n == 0:
        return 1
    if n == 1:
        return M[0][0]
    return sum(((-1) ** j) * M[0][j] * det([row[:j] + row[j + 1:] for row in M[1:]]) for j in range(n))

def lines_ok(L, d):
    for c in itertools.combinations(range(len(L)), d):
        if abs(det([[L[j][i] for j in c] for i in range(d)])) > 1:
            return False
    for i in range(d):
        if [1 if t == i else 0 for t in range(d)] not in L:
            return False
    return True

def rand_line_set(d):
    L = [[1 if t == i else 0 for t in range(d)] for i in range(d)]
    cand = [list(v) for v in itertools.product([-1, 0, 1], repeat=d) if any(v)]
    random.shuffle(cand)
    for v in cand[:random.randint(0, len(cand))]:
        if v not in L and lines_ok(L + [v], d):
            L.append(v)
    return L

def test_bound(d, trials=200):
    worst, count = 0.0, 0
    for _ in range(trials):
        L = rand_line_set(d)
        r, m = random.randint(1, 3), random.randint(1, 3)
        k = random.randint(1, min(3, r * d))
        V = [[random.randint(-3, 3) for _ in range(m)] for _ in range(r)]
        col = [random.randrange(m) for _ in range(k)]
        lin = [random.randrange(len(L)) for _ in range(k)]
        rho = [random.randrange(r * d) for _ in range(k)]
        M = [[V[rho[t] // d][col[s]] * L[lin[s]][rho[t] % d] for t in range(k)] for s in range(k)]
        D = abs(det(M))
        vol = 1
        for s in range(k):
            vol *= sum(abs(V[j][col[s]]) for j in range(r))
        assert D <= vol, ("VIOLATION", d, L, V, col, lin, rho, D, vol)
        count += 1
        if vol > 0:
            worst = max(worst, D / vol)
    return count, worst

def test_minors(d, trials=60):
    cnt = bad = 0
    for _ in range(trials):
        L = rand_line_set(d)
        for m in range(1, d + 1):
            for rows in itertools.combinations(range(d), m):
                for cols in itertools.combinations(range(len(L)), m):
                    cnt += 1
                    if abs(det([[L[c][r] for c in cols] for r in rows])) > 1:
                        bad += 1
    return cnt, bad

if __name__ == "__main__":
    random.seed(1)
    for d in [1, 2, 3]:
        c, w = test_bound(d)
        print(f"d={d}: bound holds on {c} random instances; max |det|/volume = {w:.3f}")
    for d in [2, 3, 4]:
        c, b = test_minors(d)
        print(f"d={d}: lower-order minors of Lam checked {c}, violations of |minor|<=1: {b}")

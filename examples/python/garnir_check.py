"""Numerical check of the Garnir relation  G e_t = 0  over Q.

Permutations act on entries.  For a tableau t of shape lam:
  e_t = sum_{c in C_t} sgn(c) {c t}            (polytabloid, C_t = column group)
  G   = sum_{r in R} sgn(r) r                   (R = transversal of S_A x S_B in S_{A u B})
  N   = sum_{s in S_{A u B}} sgn(s) s = G * K,  K = sum_{k in S_A x S_B} sgn(k) k.
Facts checked:  k e_t = sgn(k) e_t (k in S_A x S_B inside C_t);  N e_t = 0;
hence |A|!|B|! G e_t = 0, so G e_t = 0 over Q.
Reference: James, LNM 682, Thm 7.2/8.? (Garnir relations); Fulton, Young Tableaux, 7.4.
"""
from fractions import Fraction
from itertools import permutations, product

def sgn(p):
    s, seen = 1, set()
    for i in range(len(p)):
        if i in seen: continue
        j, l = i, 0
        while j not in seen: seen.add(j); j = p[j]; l += 1
        s *= -1 if l % 2 == 0 else 1
    return s

def tableaux(lam):
    n = sum(lam)
    for w in permutations(range(n)):
        rows, k = [], 0
        for l in lam: rows.append(tuple(w[k:k+l])); k += l
        yield tuple(rows)

def act(p, t): return tuple(tuple(p[x] for x in r) for r in t)
def tabloid(t): return tuple(frozenset(r) for r in t)
def col(t, j): return [r[j] for r in t if len(r) > j]

def colgroup(t, n):
    cols = [col(t, j) for j in range(len(t[0]))]
    for ps in product(*[list(permutations(c)) for c in cols]):
        p = list(range(n))
        for c, q in zip(cols, ps):
            for a, b in zip(c, q): p[a] = b
        yield tuple(p)

def vec_act(p, v):
    out = {}
    for tb, c in v.items():
        k = tuple(frozenset(p[x] for x in r) for r in tb); out[k] = out.get(k, 0) + c
    return out

def add(u, v, a=1):
    for k, c in v.items(): u[k] = u.get(k, 0) + a * c

def polytabloid(t, n):
    v = {}
    for c in colgroup(t, n): add(v, {tabloid(act(c, t)): Fraction(1)}, sgn(c))
    return v

def nz(v): return {k: c for k, c in v.items() if c != 0}

def check(lam):
    n = sum(lam); cnt = 0
    for t in tableaux(lam):
        e = polytabloid(t, n)
        for j in range(lam[0] - 1):
            lj = len(col(t, j)); lj1 = len(col(t, j + 1))
            for i in range(1, lj1 + 1):          # i = 1-based row
                A = [t[r][j] for r in range(i - 1, lj)]
                B = [t[r][j + 1] for r in range(0, i)]
                X = A + B; m = len(A) + len(B)
                reps, seen = [], set()
                for q in permutations(X):
                    p = list(range(n))
                    for a, b in zip(X, q): p[a] = b
                    key = frozenset(p[a] for a in A)
                    if key not in seen: seen.add(key); reps.append(tuple(p))
                G = {}
                for r in reps: add(G, vec_act(r, e), sgn(r))
                assert nz(G) == {}, (lam, t, j, i)
                # N e = 0 and k e = sgn(k) e on S_A x S_B
                N = {}
                for q in permutations(X):
                    p = list(range(n))
                    for a, b in zip(X, q): p[a] = b
                    add(N, vec_act(tuple(p), e), sgn(p))
                assert nz(N) == {}
                for qa in permutations(A):
                    for qb in permutations(B):
                        p = list(range(n))
                        for a, b in zip(A + B, qa + qb): p[a] = b
                        w = vec_act(tuple(p), e)
                        assert nz({k: w.get(k, 0) - sgn(p) * e.get(k, 0) for k in set(w) | set(e)}) == {}
                cnt += 1
    print(lam, "Garnir sets checked:", cnt, "all G e_t = 0")

for lam in [(2, 2), (3, 1), (3, 2)]: check(lam)

"""Exchange formula for the recursive product on every partition.

product_rec(t) = prod over boxes (e, k) of nu, entered in the order of the path, of
    step(shape before the box, k, e) = prod_{r<k} D/(D-1),  D = (R_r - e) + (k - r),
R_r the length of row r before the box is added (the box is a corner of the shape after).
Claim: if t -> u exchanges x in the box (r, c) with x+1 in (s, e), r < s, e < c (x moves up and right in u),
then product_rec(t) = (1 - 1/g^2) * product_rec(u),  g = (c - e) + (s - r)."""
from fractions import Fraction
import sys

def partitions(n, maxpart=None):
    if maxpart is None: maxpart = n
    if n == 0: yield (); return
    for p in range(min(n, maxpart), 0, -1):
        for rest in partitions(n - p, p): yield (p,) + rest

def syts(nu):
    nu = list(nu)
    def go(shape, n, E):
        if n == sum(nu): yield dict(E); return
        for r in range(len(nu)):
            c = shape[r]
            if c < nu[r] and (r == 0 or shape[r-1] > c):
                shape[r] += 1; E[(r, c)] = n
                yield from go(shape, n+1, E)
                shape[r] -= 1; del E[(r, c)]
    yield from go([0]*len(nu), 0, {})

def ratio(D): return Fraction(D, D-1)

def product_rec(E, nu):
    p = Fraction(1)
    boxes = sorted(E, key=lambda b: E[b])
    shape = [0]*len(nu)
    for (k, e) in boxes:
        for r in range(k):
            p *= ratio((shape[r] - e) + (k - r))
        shape[k] += 1
    return p

bad = 0; tested = 0
for n in range(1, int(sys.argv[1]) if len(sys.argv) > 1 else 8):
    for nu in partitions(n):
        ts = list(syts(nu))
        for E in ts:
            inv = {v: b for b, v in E.items()}
            for x in range(n-1):
                (r, c), (s, e) = inv[x], inv[x+1]
                if r < s and e < c:
                    F = dict(E); F[(r, c)] = x+1; F[(s, e)] = x
                    # F is standard iff it is a filling with increasing rows and columns
                    ok = all(F.get((a, b+1), 10**9) > F[(a, b)] for (a, b) in F) and all(F.get((a+1, b), 10**9) > F[(a, b)] for (a, b) in F)
                    if not ok: continue
                    g = (c - e) + (s - r)
                    w = 1 - Fraction(1, g*g)
                    tested += 1
                    if product_rec(E, nu) != w * product_rec(F, nu): bad += 1
print("exchanges tested", tested, "failures", bad)

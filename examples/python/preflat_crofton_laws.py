#!/usr/bin/env python3
"""Exact test of the preflat laws for the cut-rank Crofton price on 3-leg tensors over Q.

F(y, t) = sum_i m_i(y) * log2 rank(flattening of t, leg i | other legs),   F(y, 0) = 0,
m_i = (d_ij + d_ik - d_jk)/2 >= 0 (measure of lines isolating site i from the other two; triangle
inequality).  Placements use points with rational mutual distances, so all weights are exact.
Values are vectors (prime -> Fraction coefficient of log p); order is the real order, decided
exactly by comparing integer products.  Checks (zero), (mono), (mul), (push), (wire); and
shows the failure of a sum law.  Usage: python3 preflat_crofton_laws.py [trials]
"""
import itertools, random, sys
from fractions import Fraction as Q
from math import isqrt, prod

def rank(M):
    M = [row[:] for row in M]; r = 0
    for c in range(len(M[0]) if M else 0):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, len(M)):
            f = M[i][c] / M[r][c]
            if f: M[i] = [a - f * b for a, b in zip(M[i], M[r])]
        r += 1
    return r

# tensor: (shape, dict idx->Q) with exactly 3 legs
def flat_rank(t, i):
    shape, e = t
    rest = [j for j in range(3) if j != i]
    rows = list(itertools.product(*[range(shape[j]) for j in rest]))
    M = []
    for a in range(shape[i]):
        row = []
        for b in rows:
            idx = [0] * 3; idx[i] = a
            for j, v in zip(rest, b): idx[j] = v
            row.append(e.get(tuple(idx), Q(0)))
        M.append(row)
    return rank(M)

def factor(n):
    f = {}; p = 2
    while n > 1:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    return f

def price(m, t):
    """vector prime -> coefficient of log p"""
    v = {}
    for i in range(3):
        r = flat_rank(t, i)
        if r == 0: return {}                      # zero tensor
        for p, k in factor(r).items(): v[p] = v.get(p, 0) + m[i] * k
    return {p: c for p, c in v.items() if c}

def sub(u, v):
    w = dict(u)
    for p, c in v.items(): w[p] = w.get(p, 0) - c
    return {p: c for p, c in w.items() if c}

def sign(v):
    """exact sign of sum c_p log p"""
    if not v: return 0
    from math import lcm
    d = lcm(*[c.denominator for c in v.values()])
    pos = prod(p ** int(c * d) for p, c in v.items() if c > 0)
    neg = prod(p ** int(-c * d) for p, c in v.items() if c < 0)
    return (pos > neg) - (pos < neg)

def weights(d01, d02, d12):
    return [Q(d01 + d02 - d12, 2), Q(d01 + d12 - d02, 2), Q(d02 + d12 - d01, 2)]

TRIPLES = [(5, 5, 6), (4, 3, 5), (13, 13, 10), (5, 5, 8), (3, 4, 5), (0, 5, 5), (0, 0, 0), (5, 0, 5)]

def rand_tensor(shape, rng, density=0.6):
    e = {}
    for idx in itertools.product(*[range(s) for s in shape]):
        if rng.random() < density: e[idx] = Q(rng.randint(-2, 2))
    return (shape, {k: v for k, v in e.items() if v})

def restrict(t, new, rng):
    """(A0 x A1 x A2) t with random matrices A_j : new[j] x shape[j]"""
    shape, e = t
    A = [[[Q(rng.randint(-1, 1)) for _ in range(shape[j])] for _ in range(new[j])] for j in range(3)]
    out = {}
    for idx in itertools.product(*[range(s) for s in new]):
        s = Q(0)
        for src, v in e.items():
            s += v * A[0][idx[0]][src[0]] * A[1][idx[1]][src[1]] * A[2][idx[2]][src[2]]
        if s: out[idx] = s
    return (new, out)

def kron(s, t):
    (a, x), (b, y) = s, t
    shape = tuple(p * q for p, q in zip(a, b)); e = {}
    for i, u in x.items():
        for j, w in y.items():
            e[tuple(i[k] * b[k] + j[k] for k in range(3))] = u * w
    return (shape, e)

def push(h, t):
    """new leg i groups the old legs j with h(j)=i (empty fibre: dimension 1)"""
    shape, e = t
    fib = [[j for j in range(3) if h[j] == i] for i in range(3)]
    dims = [prod(shape[j] for j in f) for f in fib]
    out = {}
    for idx, v in e.items():
        new = []
        for f in fib:
            k = 0
            for j in f: k = k * shape[j] + idx[j]
            new.append(k)
        out[tuple(new)] = v
    return (tuple(dims), out)

def dsum(s, t):
    (a, x), (b, y) = s, t
    shape = tuple(p + q for p, q in zip(a, b)); e = dict(x)
    for i, v in y.items(): e[tuple(i[k] + a[k] for k in range(3))] = v
    return (shape, e)

def main(N):
    rng = random.Random(1); bad = 0
    # fixed side lengths -> weights; push compares y with y∘h, so distances come from a point set
    pts = [(0, 0), (3, 4), (6, 0), (3, -4), (0, 0)]
    def dist(p, q):
        s = (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2; r = isqrt(s); assert r * r == s; return r
    def mw(y): return weights(dist(y[0], y[1]), dist(y[0], y[2]), dist(y[1], y[2]))
    ys = [tuple(c) for c in itertools.product(pts, repeat=3)]
    for _ in range(N):
        y = rng.choice(ys); m = mw(y)
        assert all(x >= 0 for x in m)
        t = rand_tensor(tuple(rng.randint(1, 2) for _ in range(3)), rng)
        # zero
        z = (t[0], {}); assert price(m, z) == {}
        # mono (restriction)
        if price(m, t):
            s = restrict(t, tuple(rng.randint(1, 3) for _ in range(3)), rng)
            if price(m, s) and sign(sub(price(m, t), price(m, s))) < 0: bad += 1; print("MONO FAIL", y, t, s)
        # mul
        u = rand_tensor(tuple(rng.randint(1, 2) for _ in range(3)), rng)
        if price(m, t) and price(m, u):
            lhs = price(m, kron(t, u)); rhs = {}
            for v in (price(m, t), price(m, u)):
                for p, c in v.items(): rhs[p] = rhs.get(p, 0) + c
            if sub(lhs, rhs): bad += 1; print("MUL FAIL")
        # push
        h = tuple(rng.randrange(3) for _ in range(3))
        if price(m, t):
            yh = tuple(y[h[j]] for j in range(3))
            if sub(price(m, push(h, t)) if False else price(mw(y), push(h, t)), price(mw(yh), t)): bad += 1; print("PUSH FAIL", y, h)
    # wire: place (p,q,q), tensor = EPR(2) on legs 0,1, trivial leg 2: price = |pq| log 2
    for p, q in itertools.product(pts, repeat=2):
        m = mw((p, q, q)); epr = ((2, 2, 1), {(0, 0, 0): Q(1), (1, 1, 0): Q(1)})
        if sub(price(m, epr), {2: Q(dist(p, q))} if dist(p, q) else {}): bad += 1; print("WIRE FAIL")
    # sum law: F(s+t) vs F(s)+F(t)
    m = Q(1, 4), Q(1, 2), Q(1, 4)
    s = ((2, 2, 1), {(0, 0, 0): Q(1), (1, 1, 0): Q(1)})        # EPR on legs 0,1
    t = ((1, 2, 2), {(0, 0, 0): Q(1), (0, 1, 1): Q(1)})        # EPR on legs 1,2
    tot = {}
    for v in (price(m, s), price(m, t)):
        for p, c in v.items(): tot[p] = tot.get(p, 0) + c
    print("sum law: sign F(s+t)-F(s)-F(t) =", sign(sub(price(m, dsum(s, t)), tot)), "(0 would mean additive)")
    print("law violations:", bad, "over", N, "random instances")
    return bad

if __name__ == "__main__":
    sys.exit(1 if main(int(sys.argv[1]) if len(sys.argv) > 1 else 300) else 0)

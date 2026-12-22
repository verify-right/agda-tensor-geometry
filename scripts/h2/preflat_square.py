#!/usr/bin/env python3
"""Numerical tests of the interface fields of Arithmetic.SquareValuePlaced against
two explicit preflats in the sense of Eto, "The Integers We Thought We Knew", Def. 3.2.

  Cr    Crofton-type preflat of Appendix B.3: integral over lines of log rank of the flattening
        (measure of lines separating p,q = |p-q|).  A preflat that is not a flat.
  Star  tree-metric functional: sum over the four vertex legs of log rank(leg | rest).
        Satisfies zero, mono, mul, push and the wire law for the pairs used by Theorem 7.8
        (spokes O-v at distance 1, diagonals at distance 2); its sides are 2, not sqrt 2, so it is
        a model of the five-site laws, not a preflat.

Legs: a, a', b, b', O  at (1,0), (-1,0), (0,1), (0,-1), (0,0).  Run:  python3 preflat_square.py
Exits nonzero if a field that should hold fails or a field expected to fail does not.
"""
import itertools, math, sys
import numpy as np

PTS = {'a': (1, 0), "a'": (-1, 0), 'b': (0, 1), "b'": (0, -1), 'O': (0, 0)}
LEGS = list(PTS)

def cut_measures(points, n=40000):
    """measure (1/2 dphi ds) of lines inducing each unordered cut of the leg set."""
    m = {}
    k = len(points)
    for t in range(n):
        phi = math.pi * (t + 0.5) / n
        u = (math.cos(phi), math.sin(phi))
        proj = sorted((p[0]*u[0] + p[1]*u[1], i) for i, p in enumerate(points))
        for j in range(k - 1):
            gap = proj[j+1][0] - proj[j][0]
            if gap <= 1e-12:
                continue
            A = frozenset(i for _, i in proj[:j+1])
            B = frozenset(range(k)) - A
            key = min(A, B, key=lambda s: (len(s), sorted(s)))
            m[key] = m.get(key, 0.0) + 0.5 * gap * math.pi / n
    return m

_CACHE = {}
def measures(placement):
    key = tuple(placement)
    if key not in _CACHE:
        _CACHE[key] = cut_measures(list(placement))
    return _CACHE[key]

def flat_rank(T, A):
    axes = list(range(T.ndim))
    B = [i for i in axes if i not in A]
    M = np.transpose(T, list(A) + B).reshape(int(np.prod([T.shape[i] for i in A])), -1)
    return int(np.linalg.matrix_rank(M))

def Cr(T, placement):
    if not T.any():
        return 0.0
    return sum(mu * math.log(flat_rank(T, sorted(A))) for A, mu in measures(placement).items())

def Star(T, placement):
    """leaves = legs not placed at the centre (0,0)."""
    if not T.any():
        return 0.0
    leaves = [i for i, p in enumerate(placement) if tuple(p) != (0, 0)]
    return sum(math.log(flat_rank(T, [i])) for i in leaves)

# ---------------------------------------------------------------- tensors
def eye_pair(d, i, j, ndim=5, dims=None):
    shape = [1]*ndim
    shape[i] = shape[j] = d
    T = np.zeros(shape)
    for x in range(d):
        idx = [0]*ndim; idx[i] = idx[j] = x
        T[tuple(idx)] = 1
    return T

def kron(S, T):
    """legwise product: alphabets multiply."""
    assert S.ndim == T.ndim
    n = S.ndim
    out = np.einsum(S, list(range(n)), T, list(range(n, 2*n)), [x for k in range(n) for x in (k, n+k)])
    return out.reshape([S.shape[k]*T.shape[k] for k in range(n)])

def square(C):
    q = C.shape[0]
    T = np.zeros((q, q, q, q, 1))
    for h in range(q):
        for k in range(q):
            T[h, h, k, k, 0] = C[h, k]
    return T

def extend_front(T):
    return T.reshape((1,) + T.shape)

def X(m):  # two diagonal EPR pairs, alphabet m, on a a' b b' (4 legs)
    return square(np.ones((m, m)))[..., 0]

def five(T4):
    return T4.reshape(T4.shape + (1,))

# ---------------------------------------------------------------- harness
FAIL = []
def check(name, cond, detail=""):
    print(("ok   " if cond else "FAIL ") + name + (("  " + detail) if detail else ""))
    if not cond:
        FAIL.append(name)

def close(x, y, tol=2e-3):
    return abs(x - y) <= tol

def main():
    rng = np.random.default_rng(1)
    P5 = list(PTS.values())
    P4 = P5[:4]
    for F, Fname in ((Cr, 'Cr'), (Star, 'Star')):
        print(f"--- {Fname}")
        # wire law (Thm 3.12) at the pairs used
        for (i, j) in ((0, 1), (2, 3), (4, 0), (4, 1), (4, 2), (4, 3)):
            r = 5
            d = math.dist(P5[i], P5[j])
            check(f"wire {LEGS[i]}-{LEGS[j]} = {d:g} log r", close(F(eye_pair(r, i, j), P5), d*math.log(r)))
        if Fname == 'Cr':
            check("wire side a-b = sqrt2 log r", close(F(eye_pair(5, 0, 2), P5), math.sqrt(2)*math.log(5)))
        # Theorem 7.8: value of T_C, including singular C with no zero entry
        for q in (2, 3):
            mats = {'random': rng.integers(1, 5, (q, q)).astype(float), 'ones': np.ones((q, q)),
                    'rank1': np.outer(np.arange(1, q+1), np.arange(2, q+2)).astype(float)}
            for nm, C in mats.items():
                v = F(square(C), P5)
                check(f"T_C value q={q} {nm}: 4 log q", close(v, 4*math.log(q)), f"{v:.4f}")
        # front: push of a trivial leg at O, either end, any site of O
        T = square(rng.integers(1, 4, (3, 3)).astype(float))[..., 0]
        v4 = F(T, P4)
        check("front: F(T;y) = F(T x <1>_O; y+O)", close(v4, F(five(T), P5)))
        check("front, centre first (extend T)", close(v4, F(extend_front(T), [P5[4]] + P4)))
        # mul / merge, nonzero
        S5 = square(rng.integers(1, 4, (2, 2)).astype(float)); T5 = square(rng.integers(1, 4, (3, 3)).astype(float))
        check("merge: F(S x T) = F(S)+F(T)", close(F(kron(S5, T5), P5), F(S5, P5) + F(T5, P5)))
        # merge at a zero factor (Placed.Merge has no nonzero hypothesis)
        Z = np.zeros_like(S5)
        lhs, rhs = F(kron(Z, T5), P5), F(Z, P5) + F(T5, P5)
        check("merge fails for a zero factor (zero law)", not close(lhs, rhs), f"F(0 x T)={lhs:.3f} F(0)+F(T)={rhs:.3f}")
        # diagonal-law and W := F . X
        for q in (2, 3, 4):
            Wq2 = F(five(X(q*q)), P5)
            pa = eye_pair(q*q, 0, 1); pb = eye_pair(q*q, 2, 3)
            check(f"diagonal-law q={q}: W(q^2) = F(pair_a)+F(pair_b)", close(Wq2, F(pa, P5) + F(pb, P5)))
            check(f"  W(q^2) = 4 log q^2", close(Wq2, 4*math.log(q*q)))
        # split: W m W n = W(mn)
        check("split: W 2 + W 3 = W 6", close(F(five(X(2)), P5) + F(five(X(3)), P5), F(five(X(6)), P5)))
        # wire-bound / bound4: four spokes at alphabet L against W L
        for L in (2, 5, 9):
            spokes = sum(F(eye_pair(L, 4, v), P5) for v in range(4))
            check(f"wire-bound/bound4 L={L}: spokes = W L", close(spokes, F(five(X(L)), P5)))
        # kept at five legs: restriction by random local maps
        T = square(rng.integers(1, 4, (3, 3)).astype(float))
        maps = [rng.integers(-2, 3, (rng.integers(1, 4), T.shape[i])).astype(float) for i in range(5)]
        R = T
        for ax, M in enumerate(maps):
            R = np.moveaxis(np.tensordot(M, R, axes=([1], [ax])), 0, ax)
        if R.any():
            check("kept: F(restriction) <= F(source)", F(R, P5) <= F(T, P5) + 1e-6)
        # mean-width law (Thm 3.4) and the `shared` price law: F(<r> x T) = F(T) + w log r
        G = np.zeros((4,)*0 + (4,)*5)
        r = 4
        G = np.zeros((r,)*5)
        for i in range(r): G[(i,)*5] = 1
        w = 2*math.sqrt(2) if Fname == 'Cr' else 4.0   # Cr: half the perimeter of the hull, lines meeting K have this measure; Star: 4 leaves
        check("mean-width: F(<r>_V) = w log r", close(F(G, P5), w*math.log(r)), f"w={w:.4f}")
        Tq = square(rng.integers(1, 4, (3, 3)).astype(float))
        check("shared: F(<r> x T) = F(T) + w log r", close(F(kron(G, Tq), P5), F(Tq, P5) + w*math.log(r)))
        # zero convention
        check("zero law: F(0)=0", F(np.zeros((2, 2, 2, 2, 1)), P5) == 0.0)
    # sum law fails for Cr (Eto B.3): equilateral triangle, n = 5
    tri = [(0, 0), (1, 0), (0.5, math.sqrt(3)/2)]
    n = 5
    S = np.zeros((n, 2*n, n)); T = np.zeros((n, 2*n, n))
    for i in range(n):
        S[i, i, 0] = 1
        T[0, n+i, i] = 1
    lhs = Cr(S + T, tri)
    rhs = max(Cr(S, tri), Cr(T, tri)) + Cr(_ghz(2), tri)
    check("Cr violates (add) at the equilateral triangle", lhs > rhs + 1e-3, f"F(S+T)={lhs:.3f} > {rhs:.3f}")
    print("FAILURES:", FAIL)
    return 1 if FAIL else 0

def _ghz(r):
    T = np.zeros((r, r, r))
    for i in range(r): T[i, i, i] = 1
    return T

if __name__ == "__main__":
    sys.exit(main())

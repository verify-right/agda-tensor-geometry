#!/usr/bin/env python3
"""Exhaustive F2 check of the cut inequality  prod_{i in I, j not in I} Q_ij(T) >= R_I(T).

Claim tested (Theorem 3.2 of the general cut extraction, stated for |F| > R_I(T)):
for a 3-leg tensor T over F2 and a cut I, the product of the pairwise EPR
numbers Q_ij over crossing pairs is at least the flattening rank R_I(T).
Over F2 the field-size hypothesis |F| > R_I(T) fails whenever R_I >= 2, so this
run tests the inequality WITHOUT the hypothesis (and separately counts the
tensors where the hypothesis holds, i.e. R_I <= 1).

Definitions.  Q_ij(T) = max m with T >= E_ij(m), where E_ij(m) has size m on
legs i,j and size 1 on the third leg k, with E_ij(m) = sum_l e_l (x) e_l (x) e_1,
and T >= S means S = (A (x) B (x) C) T for matrices A, B, C.
Method (exact).  C is a 1 x n_k row vector c, so (I (x) I (x) c)T is the
matrix M_c = sum_k c_k T[:,:,k]; then (A (x) B)M_c = (A M_c B^t) = I_m is
solvable iff rank M_c >= m.  Hence Q_ij(T) = max over c in F2^{n_k} of rank M_c,
computed by enumerating all c.  R_I(T) = rank of the flattening along I.
Non-trivial cuts of 3 legs: I = {i}, i = 0,1,2 (cut {j,k} is the complement
with the same R and the same crossing pairs).

Result: see the accompanying results file.
NOT shown: nothing about fields larger than F2, formats beyond those run,
or the theorem under its hypothesis |F| > R_I (vacuous here for R_I >= 2).
This is numerical evidence, not a proof.
"""
import sys, itertools

def rank(rows):
    r = 0
    rows = list(rows)
    basis = []
    for v in rows:
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v); r += 1
    return r

def run(fmt):
    n = fmt
    nbits = n[0] * n[1] * n[2]
    def idx(a, b, c): return (a * n[1] + b) * n[2] + c
    stats = {i: dict(total=0, holds=0, hyp=0, hyp_holds=0, cex=[]) for i in range(3)}
    for T in range(1 << nbits):
        t = lambda a, b, c: (T >> idx(a, b, c)) & 1
        # Q[(i,j)] for i<j
        Q = {}
        for i, j in ((0, 1), (0, 2), (1, 2)):
            k = 3 - i - j
            best = 0
            for c in range(1, 1 << n[k]):
                rows = []
                for a in range(n[i]):
                    m = 0
                    for b in range(n[j]):
                        s = 0
                        for kk in range(n[k]):
                            if (c >> kk) & 1:
                                x = [0, 0, 0]; x[i] = a; x[j] = b; x[k] = kk
                                s ^= t(*x)
                        m |= s << b
                    rows.append(m)
                best = max(best, rank(rows))
            Q[(i, j)] = Q[(j, i)] = best
        for i in range(3):
            rows = []
            o = [x for x in range(3) if x != i]
            for a in range(n[i]):
                m = 0
                for b in range(n[o[0]]):
                    for c in range(n[o[1]]):
                        x = [0, 0, 0]; x[i] = a; x[o[0]] = b; x[o[1]] = c
                        m |= t(*x) << (b * n[o[1]] + c)
                rows.append(m)
            R = rank(rows)
            prod = Q[(i, o[0])] * Q[(i, o[1])]
            s = stats[i]
            s['total'] += 1
            ok = prod >= R
            s['holds'] += ok
            if R <= 1:
                s['hyp'] += 1; s['hyp_holds'] += ok
            if not ok and len(s['cex']) < 3:
                s['cex'].append((T, R, Q[(i, o[0])], Q[(i, o[1])]))
    return stats

if __name__ == '__main__':
    formats = [(2,2,2), (2,2,3), (2,3,3)]
    for f in formats:
        st = run(f)
        print(f"format {f[0]}x{f[1]}x{f[2]} over F2, {2**(f[0]*f[1]*f[2])} tensors")
        for i in range(3):
            s = st[i]
            print(f"  cut I={{leg {i}}}: holds {s['holds']}/{s['total']};"
                  f" with |F|>R (R<=1): {s['hyp_holds']}/{s['hyp']};"
                  f" counterexamples (T bitmask,R,Q,Q): {s['cex']}")

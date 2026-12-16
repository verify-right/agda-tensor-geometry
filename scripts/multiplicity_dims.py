#!/usr/bin/env python3
"""Dimensions of the F2 two-variable multiplicity code of Example 5.1 (Duals of multiplicity codes, DCC 94:81, 2026):
polynomials of degree < k observed through Hasse derivatives |i| < 2 at all four points of F2^2. Expected 0,1,3,6,10,12."""
from math import comb
from itertools import product

def rank_gf2(rows):
    rows = [int(''.join(map(str, r)) or '0', 2) for r in rows]
    rank = 0
    while rows:
        pivot = max(rows)
        if pivot == 0:
            break
        rows.remove(pivot)
        top = pivot.bit_length() - 1
        rows = [r ^ pivot if (r >> top) & 1 else r for r in rows]
        rank += 1
    return rank

def dim(k):
    monos = [(e, f) for e in range(k) for f in range(k) if e + f < k]
    jets = [(0, 0), (1, 0), (0, 1)]
    rows = []
    for a1, a2 in product(range(2), repeat=2):
        for i1, i2 in jets:
            rows.append([(comb(e, i1) * comb(f, i2) * a1 ** (e - i1 if e >= i1 else 0) * a2 ** (f - i2 if f >= i2 else 0)) % 2
                         if e >= i1 and f >= i2 else 0 for e, f in monos])
    return rank_gf2([[r[c] for c in range(len(monos))] for r in rows]) if monos else 0

if __name__ == "__main__":
    dims = [dim(k) for k in range(6)]
    print(dims)
    assert dims == [0, 1, 3, 6, 10, 12]

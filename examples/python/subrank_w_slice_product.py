#!/usr/bin/env python3
"""AR-14 checks: subrank of W vs W⊠W, and slice rank of a Kronecker product.

1. W = e100+e010+e001 on (F_p^2)^3. Brute force over F_2 and F_3: no restriction (A,B,C) with
   (A⊗B⊗C)W = Δ_2 exists, so Q(W) = 1 over these fields (a check, not a proof for all fields).
2. In W⊠W the retained local words {11,00} (leg 1), {00,10} (leg 2), {00,01} (leg 3) leave exactly two
   support triples with distinct words on every leg: Δ_2 ≤ W⊠W, so Q(W⊠W) ≥ 2 > Q(W)².
3. T = e_0 ⊗ I_2 (x-slice, srk 1), S = e_0 ⊗ I_2 on legs (x,z) (y-slice, srk 1); T⊠S has dims 2×2×4 and
   restricts to Δ_2 along the support (x,y,(y,x)), so srk(T⊠S) ≥ 2 > 1·1.
"""
import itertools

W = {(1, 0, 0): 1, (0, 1, 0): 1, (0, 0, 1): 1}

def restrict(T, A, B, C, p):
    out = {}
    for (i, j, k), v in T.items():
        for a in range(2):
            for b in range(2):
                for c in range(2):
                    val = A[a][i] * B[b][j] * C[c][k] * v % p
                    if val:
                        out[(a, b, c)] = (out.get((a, b, c), 0) + val) % p
    return {k: v for k, v in out.items() if v}

def mats(p):
    return [((a, b), (c, d)) for a, b, c, d in itertools.product(range(p), repeat=4)]

for p in (2, 3):
    found = None
    ms = mats(p)
    for A in ms:
        for B in ms:
            for C in ms:
                r = restrict(W, A, B, C, p)
                if set(r) == {(0, 0, 0), (1, 1, 1)}:
                    found = (A, B, C)
                    break
            if found: break
        if found: break
    print(f"F_{p}: restriction W -> Δ_2 (support {{000,111}}) exists:", bool(found))

def kron(S, T):
    out = {}
    for (a, b, c), v in S.items():
        for (a2, b2, c2), w in T.items():
            out[((a, a2), (b, b2), (c, c2))] = v * w
    return out

WW = kron(W, W)
word = lambda t: ''.join(map(str, t))
keepX, keepY, keepZ = {(1, 1), (0, 0)}, {(0, 0), (1, 0)}, {(0, 0), (0, 1)}
rest = {k: v for k, v in WW.items() if k[0] in keepX and k[1] in keepY and k[2] in keepZ}
print("W⊠W retained support:", sorted((word(a), word(b), word(c)) for a, b, c in rest))
assert len(rest) == 2 and len({k[0] for k in rest}) == len({k[1] for k in rest}) == len({k[2] for k in rest}) == 2

T = {(0, y, y): 1 for y in range(2)}          # dims 1×2×2, x-slice
S = {(x, 0, x): 1 for x in range(2)}          # dims 2×1×2, y-slice
TS = kron(T, S)
print("T⊠S support (x,y,z):", sorted(TS))
diag = {k: v for k, v in TS.items() if k[0][1] == k[1][0] and k[0][1] == k[2][1] and k[2][0] == k[2][1]}
print("restriction to Δ_2 on x=y=z diagonal positions:", sorted(diag))

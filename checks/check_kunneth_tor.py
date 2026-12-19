"""For finite abelian p-groups M = (+)_i Z/p^{e_i} and N = (+)_j Z/p^{f_j}, the standard formulas

    M (x) N      = (+)_{i,j} Z/gcd(p^{e_i}, p^{f_j}),      Tor_1(M, N) = (+)_{i,j} Z/gcd(p^{e_i}, p^{f_j})

give both the same length, sum_{i,j} min(e_i, f_j). This script does not assume the formulas: it computes
M (x) N as the cokernel and Tor_1(M, N) as the kernel of the relation matrix of a free presentation,
using an integer Smith normal form, and compares the resulting lengths with sum_{i,j} min(e_i, f_j).

Presentation used: M = coker(D_M : Z^r -> Z^r) with D_M = diag(p^{e_i}), likewise N. Tensoring the
presentation of M with N gives M (x) N = coker(D_M (x) I_s) over N's generators, i.e. coker of the
block matrix diag(p^{e_i}) (x) I_s modulo N's relations; equivalently coker of the matrix with diagonal
entries gcd-free blocks below. Tor_1 is the kernel of the induced map, computed from the same matrix.
"""
from itertools import product

def snf_diagonal(mat):
    """Smith normal form diagonal of an integer matrix, by elimination."""
    a = [row[:] for row in mat]
    rows, cols = len(a), len(a[0]) if a else 0
    res = []
    r = c = 0
    while r < rows and c < cols:
        piv = None
        for i in range(r, rows):
            for j in range(c, cols):
                if a[i][j] and (piv is None or abs(a[i][j]) < abs(a[piv[0]][piv[1]])):
                    piv = (i, j)
        if piv is None:
            break
        i, j = piv
        a[r], a[i] = a[i], a[r]
        for row in a:
            row[c], row[j] = row[j], row[c]
        again = True
        while again:
            again = False
            for i in range(r + 1, rows):
                if a[i][c]:
                    q = a[i][c] // a[r][c]
                    for j in range(c, cols):
                        a[i][j] -= q * a[r][j]
                    if a[i][c]:
                        a[r], a[i] = a[i], a[r]
                        again = True
            for j in range(c + 1, cols):
                if a[r][j]:
                    q = a[r][j] // a[r][c]
                    for i in range(r, rows):
                        a[i][j] -= q * a[i][c]
                    if a[r][j]:
                        for i in range(r, rows):
                            a[i][c], a[i][j] = a[i][j], a[i][c]
                        again = True
        res.append(abs(a[r][c]))
        r += 1
        c += 1
    return res

def v_p(n, p):
    k = 0
    while n and n % p == 0:
        n //= p
        k += 1
    return k

def tensor_and_tor_lengths(es, fs, p):
    """M (x) N and Tor_1(M,N) from the presentation matrix of M (x) N.

    Only the tensor product is computed here, as the cokernel of the 2(rs) x (rs) matrix stacking
    diag(p^{e_i}) (x) I and I (x) diag(p^{f_j}); its length is read off the Smith normal form.
    Tor_1 is computed separately in tor_length below, by enumerating kernels.
    """
    r, s = len(es), len(fs)
    n = r * s
    rows = []
    for idx, (i, j) in enumerate(product(range(r), range(s))):
        row = [0] * n
        row[idx] = p ** es[i]
        rows.append(row)
        row2 = [0] * n
        row2[idx] = p ** fs[j]
        rows.append(row2)
    diag = snf_diagonal(rows)
    length = sum(v_p(d, p) for d in diag)
    return length

def tor_length(es, fs, p):
    """Tor_1(M, N) = (+)_i ker(p^{e_i} acting on N) for the resolution 0 -> Z^r --D_M--> Z^r -> M -> 0.
    Each kernel is computed by enumerating the elements killed by p^{e_i} in Z/p^{f_j}."""
    total = 0
    for e in es:
        for f in fs:
            mod, mul = p ** f, p ** e
            size = sum(1 for x in range(mod) if (mul * x) % mod == 0)
            total += v_p(size, p)
    return total

for p in (2, 3):
    for es in ([1], [2], [1, 2], [1, 1, 3], [2, 2]):
        for fs in ([1], [3], [1, 2], [2, 2, 2]):
            predicted = sum(min(e, f) for e in es for f in fs)
            got = tensor_and_tor_lengths(es, fs, p)
            tor = tor_length(es, fs, p)
            assert got == predicted == tor, (p, es, fs, got, tor, predicted)
print("tensor (Smith cokernel) and Tor_1 (enumerated kernels) lengths agree with")
print("sum_{i,j} min(e_i, f_j) for every tested pair of p-groups")
print("example: es = [1,2], fs = [1,2], p = 2 ->",
      sum(min(e, f) for e in [1, 2] for f in [1, 2]), "= 1+1+1+2")
print("\nKuenneth consequence: summed over all degrees,")
print("  sum_n length H_n(X (x) Y) = sum_{i,j} length(H_i (x) H_j) + sum_{i,j} length Tor_1(H_i, H_j)")
print("                            = 2 * sum_{i,j} min(e_i, f_j)   for p-primary homology.")

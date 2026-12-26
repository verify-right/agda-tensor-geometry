"""Exhaustive check: no 2x2 matrix U over F_2 flushes M1, M2, M3 (see Arithmetic.FlushCounterexampleF2)."""
from itertools import product

W = [(1, 0), (0, 1), (1, 1)]  # M_i = e_i * w_i, a 3x2 matrix with one nonzero row


def rank(rows):
    rows, r = [int("".join(map(str, v)), 2) for v in rows], 0
    for bit in reversed(range(3)):
        piv = next((x for x in rows if x >> bit & 1), None)
        if piv is None:
            continue
        rows = [x ^ piv if x >> bit & 1 and x != piv else x for x in rows if x != piv]
        r += 1
    return r


def mat(i):
    return [[W[i][j] if row == i else 0 for j in range(2)] for row in range(3)]


cols = [tuple(mat(i)[row][j] for row in range(3)) for i in range(3) for j in range(2)]
assert rank(cols) == 3
good = invertible = 0
for u in product([0, 1], repeat=4):
    U = [[u[0], u[1]], [u[2], u[3]]]
    inv = (U[0][0] * U[1][1] - U[0][1] * U[1][0]) % 2 == 1
    invertible += inv
    flushed = []
    for i in range(3):
        flushed.append(tuple(sum(mat(i)[r][k] * U[k][0] for k in range(2)) % 2 for r in range(3)))
    good += rank(flushed) == 3
print("matrices U: 16, invertible:", invertible, ", flushing:", good)
assert good == 0

"""Row length L = #{entries of row r below t(q)} equals the length of row r of the shape before q is added,
and the product of Delta/(Delta-1) computed by recursion on the growth path equals the tableau product."""
from fractions import Fraction
from itertools import permutations

def syts(a, k):
    """standard tableaux of the a x k rectangle as E[r][c] (row r, column c)."""
    d = a * k
    def go(shape, n, E):
        if n == d:
            yield [row[:] for row in E]; return
        for r in range(a):
            c = shape[r]
            if c < k and (r == 0 or shape[r-1] > c):
                shape[r] += 1; E[r][c] = n
                yield from go(shape, n+1, E)
                shape[r] -= 1
    yield from go([0]*a, 0, [[None]*k for _ in range(a)])

def by_tableau(E, a, k):
    p = Fraction(1)
    for s in range(a):
        for e in range(k):
            for r in range(s):
                arm = sum(1 for c in range(k) if E[r][c] < E[s][e])
                D = (arm - e) + (s - r)
                p *= Fraction(D, D - 1)
    return p

def by_path(E, a, k):
    """recursion on the path: corner of the last box, shape without it."""
    order = sorted(((E[r][c], r, c) for r in range(a) for c in range(k)))
    shape = [0]*a
    p = Fraction(1)
    for m, s, e in order:
        assert e == shape[s]
        for r in range(s):
            L = shape[r]           # length of row r before q is added
            D = (L - e) + (s - r)
            p *= Fraction(D, D - 1)
        shape[s] += 1
    return p

for a, k in [(2,2),(2,3),(3,2),(3,3),(2,4),(4,2),(3,4)]:
    n = 0
    for E in syts(a, k):
        assert by_tableau(E, a, k) == by_path(E, a, k); n += 1
    print(a, k, n, "ok")

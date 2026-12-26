"""Gram determinant and seminormal norms of the standard polytabloids of a rectangle with a rows and k columns.

Notation as in jucys_murphy_polytabloids.py. b_i are the standard polytabloids in increasing lex order of their words,
G(i, j) = <b_i, b_j>. F_i = sum_{s >= i} c(i, s) b_s is the integer Gram-Schmidt vector constructed in
Arithmetic.JucysMurphyEigenbasis (projection away from the later b_s, without division), N_i = <F_i, F_i>.

Checked with exact arithmetic for every listed shape:
  A  prod c(i,i)^2 * det G = prod N_i;
  B  different standard tableaux have different content vectors;
  C  if t_j is t_i with m and m+1 exchanged, i < j, and D = content_i(m+1) - content_i(m), then
     (D^2 - 1) * N_j * c(i,i)^2 = D^2 * N_i * c(j,j)^2;
  D  N_i / c(i,i)^2 = (a!)^k * R(t_i), R(t) = product of 1 - 1/D(x,y)^2 over the pairs of boxes x, y with x strictly above
     and strictly to the right of y and t(x) < t(y), where D(x,y) is the difference of the contents;
  E  from every i except the last an exchange as in C leads to some j > i; the last tableau is filled column by column.
C is also evaluated with the opposite ratio, which must fail: this guards against a check that accepts both orders.

Run: python3 -I examples/python/seminormal_gram.py
"""
import itertools
from fractions import Fraction
from math import factorial, prod


def standard_tableaux(a, k):
    """Standard tableaux as tuples of columns."""
    found = []

    def grow(n, columns):
        if n == a * k:
            found.append(tuple(map(tuple, columns)))
            return
        for c in range(k):
            if len(columns[c]) < a and (c == 0 or len(columns[c - 1]) > len(columns[c])):
                columns[c].append(n)
                grow(n + 1, columns)
                columns[c].pop()

    grow(0, [[] for _ in range(k)])
    return found


def places(t):
    """entry -> (row, column)"""
    return {e: (r, c) for c, column in enumerate(t) for r, e in enumerate(column)}


def row_word(t):
    p = places(t)
    return tuple(p[e][0] for e in range(len(p)))


def sign(p):
    return (-1) ** sum(x > y for x, y in itertools.combinations(p, 2))


def polytabloid(a, t):
    """The nonzero values of v_t, as a dictionary word -> value."""
    d = a * len(t)
    values = {}
    for choice in itertools.product(itertools.permutations(range(a)), repeat=len(t)):
        w = [0] * d
        for column, p in zip(t, choice):
            for e, x in zip(column, p):
                w[e] = x
        values[tuple(w)] = prod(map(sign, choice))
    return values


def determinant(matrix):
    m = [[Fraction(x) for x in row] for row in matrix]
    result = Fraction(1)
    for i in range(len(m)):
        p = next((r for r in range(i, len(m)) if m[r][i]), None)
        if p is None:
            return Fraction(0)
        if p != i:
            m[i], m[p] = m[p], m[i]
            result = -result
        result *= m[i][i]
        for r in range(i + 1, len(m)):
            q = m[r][i] / m[i][i]
            if q:
                m[r] = [x - q * y for x, y in zip(m[r], m[i])]
    return result


def integer_basis(gram):
    """The coefficients c(i, .) of the division-free projection, from the last vector to the first."""
    n = len(gram)
    c = [None] * n

    def with_b(x, s):
        return sum(p * q for p, q in zip(x, gram[s]))

    for i in reversed(range(n)):
        f = [int(s == i) for s in range(n)]
        for j in reversed(range(i + 1, n)):
            p, q = with_b(c[j], j), with_b(f, j)
            f = [p * x - q * y for x, y in zip(f, c[j])]
        c[i] = f
    return c


def ratio(t):
    p = places(t)
    result = Fraction(1)
    for x, y in itertools.permutations(p, 2):
        (r, c), (r1, c1) = p[x], p[y]
        if r < r1 and c > c1 and x < y:
            result *= 1 - Fraction(1, ((c - r) - (c1 - r1)) ** 2)
    return result


def check(a, k, integral):
    d = a * k
    ts = sorted(standard_tableaux(a, k), key=row_word)
    n = len(ts)
    v = [polytabloid(a, t) for t in ts]
    gram = [[sum(x * w.get(u, 0) for u, x in z.items()) for w in v] for z in v]
    if integral:
        c = integer_basis(gram)
    else:  # monic vectors; the integers of the division-free construction grow doubly exponentially with n
        c = [None] * n
        norms = [None] * n
        for i in reversed(range(n)):
            f = [Fraction(s == i) for s in range(n)]
            for j in range(i + 1, n):
                q = sum(x * y for x, y in zip(c[j], gram[i])) / norms[j]
                f = [x - q * y for x, y in zip(f, c[j])]
            c[i] = f
            norms[i] = sum(x * y for x, y in zip(f, gram[i]))
    N = [sum(x * y * gram[s][u] for s, x in enumerate(f) if x for u, y in enumerate(f) if y) for f in c]
    assert prod(c[i][i] ** 2 for i in range(n)) * determinant(gram) == prod(N)  # A

    contents = []
    for t in ts:
        p = places(t)
        contents.append(tuple(p[e][1] - p[e][0] for e in range(d)))
    assert len(set(contents)) == n  # B

    index = {row_word(t): i for i, t in enumerate(ts)}
    swaps = 0
    raised = set()
    for i, t in enumerate(ts):
        for m in range(d - 1):
            w = list(row_word(t))
            w[m], w[m + 1] = w[m + 1], w[m]
            j = index.get(tuple(w))
            if j is None or j <= i:
                continue
            D = contents[i][m + 1] - contents[i][m]
            assert D <= -2
            assert (D * D - 1) * N[j] * c[i][i] ** 2 == D * D * N[i] * c[j][j] ** 2  # C
            assert (D * D - 1) * N[i] * c[j][j] ** 2 != D * D * N[j] * c[i][i] ** 2
            raised.add(i)
            swaps += 1
    assert raised == set(range(n - 1))  # E
    assert row_word(ts[-1]) == tuple(range(a)) * k
    for i, t in enumerate(ts):  # D
        assert N[i] == c[i][i] ** 2 * factorial(a) ** k * ratio(t)
    print(f"{a}x{k}: {n} standard tableaux, {swaps} exchanges, det G = {determinant(gram)}; A-E hold "
          f"({'integer' if integral else 'monic'} basis)")


if __name__ == "__main__":
    for shape in [(1, 3), (3, 1), (2, 2), (2, 3), (3, 2)]:
        check(*shape, integral=True)
    for shape in [(2, 4), (4, 2), (2, 5), (3, 3)]:
        check(*shape, integral=False)

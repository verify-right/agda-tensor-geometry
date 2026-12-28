"""Young's seminormal form for the monic seminormal vectors, checked exactly for all shapes of size n <= 5.

For a standard tableau t let v_t = e_t + (standard polytabloids with tabloid strictly below {t}) be the common
eigenvector of the Jucys-Murphy elements X_m = sum_{i<m} (i m) with eigenvalues c_m(t) = column - row.
For s = (x y), y = x + 1, and r = c_y(t) - c_x(t) the script checks

    s v_t = v_t                              x, y in one row      (r = 1)
    s v_t = -v_t                             x, y in one column   (r = -1)
    s v_t = (1/r) v_t + v_{st}               y in a higher row    (r >= 2)
    s v_t = (1/r) v_t + (1 - 1/r^2) v_{st}   y in a lower row     (r <= -2)

and that the coefficient of e_t in v_t, read at the tabloid {t}, is 1.
Usage: python3 seminormal_form_check.py [n]
Agda: Arithmetic.YoungSeminormalForm.
"""
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import permutations, product


def partitions(n, largest=None):
    largest = n if largest is None else largest
    if n == 0:
        yield ()
    for k in range(min(n, largest), 0, -1):
        for rest in partitions(n - k, k):
            yield (k,) + rest


def standard(shape):
    """Tableaux as tuples of cells (row, column), indexed by the entries 0..n-1."""
    def grow(rows, cells):
        if len(cells) == sum(shape):
            yield tuple(cells)
            return
        for i, length in enumerate(shape):
            if rows[i] < length and (i == 0 or rows[i - 1] > rows[i]):
                yield from grow(rows[:i] + (rows[i] + 1,) + rows[i + 1:], cells + [(i, rows[i])])
    return list(grow((0,) * len(shape), []))


def sign(p):
    return -1 if sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p))) % 2 else 1


def polytabloid(t):
    """Coordinates of e_t; a tabloid is the tuple of the rows of the entries."""
    columns = defaultdict(list)
    for x, (_, c) in enumerate(t):
        columns[c].append(x)
    columns = list(columns.values())
    v = defaultdict(Fraction)
    for choice in product(*(list(permutations(range(len(c)))) for c in columns)):
        tabloid, sgn = [0] * len(t), 1
        for entries, p in zip(columns, choice):
            sgn *= sign(p)
            for x, k in zip(entries, p):
                tabloid[x] = t[entries[k]][0]
        v[tuple(tabloid)] += sgn
    return dict(v)


def swap(i, j, v):
    def move(r):
        r = list(r)
        r[i], r[j] = r[j], r[i]
        return tuple(r)
    return {move(r): a for r, a in v.items()}


def combine(*terms):
    v = defaultdict(Fraction)
    for q, u in terms:
        for r, a in u.items():
            v[r] += q * a
    return {r: a for r, a in v.items() if a}


def jucys_murphy(m, v):
    return combine(*((1, swap(i, m, v)) for i in range(m)))


def content(t):
    return [c - r for r, c in t]


def seminormal(t, tableaux):
    """v_t: apply (X_m - c_m(s)) / (c_m(t) - c_m(s)) for each s != t."""
    v, c = polytabloid(t), content(t)
    for s in tableaux:
        if s != t:
            d = content(s)
            m = next(m for m in range(len(t)) if c[m] != d[m])
            v = combine((Fraction(1, c[m] - d[m]), jucys_murphy(m, v)), (Fraction(-d[m], c[m] - d[m]), v))
    return v


def main():
    bound = int(sys.argv[1]) if len(sys.argv) > 1 else 5
    counts = defaultdict(int)
    for n in range(1, bound + 1):
        for shape in partitions(n):
            tableaux = standard(shape)
            vectors = {t: seminormal(t, tableaux) for t in tableaux}
            for t, v in vectors.items():
                c = content(t)
                assert v[tuple(r for r, _ in t)] == 1
                assert all(combine((1, jucys_murphy(m, v)), (-c[m], v)) == {} for m in range(n))
                for x in range(n - 1):
                    y, r = x + 1, c[x + 1] - c[x]
                    if t[x][0] == t[y][0]:
                        case, expected = "same row", v
                        assert r == 1
                    elif t[x][1] == t[y][1]:
                        case, expected = "same column", combine((-1, v))
                        assert r == -1
                    else:
                        u = list(t)
                        u[x], u[y] = u[y], u[x]
                        up = t[y][0] < t[x][0]
                        assert r >= 2 if up else r <= -2
                        case = "y higher" if up else "y lower"
                        k = 1 if up else 1 - Fraction(1, r * r)
                        expected = combine((Fraction(1, r), v), (k, vectors[tuple(u)]))
                    assert combine((1, swap(x, y, v))) == expected, (shape, t, x)
                    counts[case] += 1
    print(f"n <= {bound}:", ", ".join(f"{k}: {v}" for k, v in sorted(counts.items())))


if __name__ == "__main__":
    main()

"""Jucys-Murphy elements on the polytabloids of a rectangle with a rows and k columns (entries 0, ..., d-1, d = a k).

v_t(w) = product over the columns c of t of the sign of (w[e] for e in c); (X_m v_t)(w) = sum_{j<m} v_t(w o (j m)).
rho_t is the word whose letter at position e is the row of e. Standard tableaux are sorted by rho_t.

For every standard t and every m this script checks:
  A  X_m v_t is an integral combination of standard polytabloids, at every word (only if a^d <= 5000);
  B  (X_m v_t)(rho_t) = column - row of the entry m, and this is the diagonal coefficient;
  C  the coefficient of v_s in X_m v_t is 0 for rho_s < rho_t.
Agda: Arithmetic.PolytabloidAction.jm-span, Arithmetic.JucysMurphyLeading.jm-leading, Arithmetic.JucysMurphyMatrix.J-lower.
It also counts the nonzero terms v_t(rho_s o (j m)) with rho_s < rho_t: the zeros in C come from cancellation, not termwise.

Run: python3 -I examples/python/jucys_murphy_polytabloids.py
"""
import itertools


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


def sign(word):
    s = 1
    for x, y in itertools.combinations(word, 2):
        if x == y:
            return 0
        if x > y:
            s = -s
    return s


def polytabloid(t, w):
    p = 1
    for column in t:
        p *= sign([w[e] for e in column])
    return p


def row_word(t):
    return tuple(r for _, r in sorted((e, r) for column in t for r, e in enumerate(column)))


def swapped(w, i, j):
    w = list(w)
    w[i], w[j] = w[j], w[i]
    return tuple(w)


def jucys_murphy(t, m, w):
    return sum(polytabloid(t, swapped(w, j, m)) for j in range(m))


def content(t, m):
    return next(c - column.index(m) for c, column in enumerate(t) if m in column)


def check(a, k):
    d = a * k
    tableaux = sorted(standard_tableaux(a, k), key=row_word)
    words = [row_word(t) for t in tableaux]
    n = len(tableaux)
    pivot = [[polytabloid(t, w) for w in words] for t in tableaux]  # pivot[s][j] = v_s(rho_j), 0 for j < s
    assert all(pivot[s][j] == (j == s) for s in range(n) for j in range(s + 1))
    all_words = a ** d <= 5000
    values = [[polytabloid(t, w) for t in tableaux] for w in itertools.product(range(a), repeat=d)] if all_words else []
    uncancelled = 0
    for m in range(d):
        for i, t in enumerate(tableaux):
            rest = [jucys_murphy(t, m, w) for w in words]
            assert rest[i] == content(t, m)  # B
            row = []
            for s in range(n):
                row.append(rest[s])
                rest = [x - row[s] * p for x, p in zip(rest, pivot[s])]
            assert not any(row[:i]) and row[i] == content(t, m)  # C, B
            if all_words:  # A
                for w, value in zip(itertools.product(range(a), repeat=d), values):
                    assert jucys_murphy(t, m, w) == sum(x * y for x, y in zip(row, value))
            uncancelled += sum(polytabloid(t, swapped(words[s], j, m)) != 0 for s in range(i) for j in range(m))
    print(f"{a}x{k}: {n} standard tableaux; A {'holds' if all_words else 'not run'}, B and C hold; "
          f"{uncancelled} nonzero terms cancel in C")


if __name__ == "__main__":
    for shape in [(2, 1), (1, 3), (2, 2), (2, 3), (3, 2), (2, 4), (3, 3), (2, 5), (4, 2)]:
        check(*shape)

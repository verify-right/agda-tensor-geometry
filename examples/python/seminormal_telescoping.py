"""The box-pair product R(t) as a product of factors D/(D - 1), and the growth-path model of standard tableaux.

Shape: a rows, k columns. The box in row r and column c has content c - r. t(r, c) is the entry, 0 <= t < a k.
For a box q = (s, e) and a row r < s let
  L(r, q) = number of entries of row r that are smaller than t(q),
  D(r, q) = (L(r, q) - r) - (e - s), the content of the first free box of row r at the time t(q), minus the content of q.

Checked with exact arithmetic for every standard tableau of every listed shape:
  A  for one row r < s:  prod_{c > e, t(r, c) < t(q)} (1 - 1/d^2) = (s - r)/(s - r + 1) * D/(D - 1),
     where d = (c - r) - (e - s); in particular D >= 2;
  B  (a!)^k * R(t) = prod_q prod_{r < s} D(r, q)/(D(r, q) - 1);
  C  let x lie in p = (r, c), x + 1 in q = (s, e), r < s, e < c, and let t' be t with x and x + 1 exchanged. With d as in A
     the factor of (r, q) is d/(d - 1) in t' and (d + 1)/d in t, and no other factor changes;
  D  the growth path (rows of the entries d - 1, ..., 0) is a bijection onto the paths of the shape, and carries the exchanges
     in C to the exchanges of consecutive steps.
B without the factor (a!)^k must fail for a >= 2: this guards against a vacuous comparison.

Run: python3 -I examples/python/seminormal_telescoping.py
"""
from fractions import Fraction
from math import factorial, prod


def paths(shape):
    """Growth paths read from the last box: tuples of rows."""
    if not any(shape):
        yield ()
        return
    for r, x in enumerate(shape):
        if x and (r + 1 == len(shape) or shape[r + 1] < x):
            smaller = shape[:r] + (x - 1,) + shape[r + 1:]
            for rest in paths(smaller):
                yield (r,) + rest


def tableau(a, k, path):
    """(row, column) -> entry."""
    shape, t = [k] * a, {}
    for n, r in zip(reversed(range(len(path))), path):
        shape[r] -= 1
        t[r, shape[r]] = n
    return t


def is_standard(t):
    return all((r + 1, c) not in t or t[r + 1, c] > e for (r, c), e in t.items()) and \
        all((r, c + 1) not in t or t[r, c + 1] > e for (r, c), e in t.items())


def distance(t, r, q, k):
    s, e = q
    arm = sum(t[r, c] < t[q] for c in range(k))
    return (arm - r) - (e - s)


def factors(t, k):
    return {(r, q): Fraction(d, d - 1) for q in t for r in range(q[0]) for d in [distance(t, r, q, k)]}


def pair_product(t, r, q, k):
    s, e = q
    return prod((1 - Fraction(1, ((c - r) - (e - s)) ** 2) for c in range(e + 1, k) if t[r, c] < t[q]), start=Fraction(1))


def check(a, k):
    all_paths = list(paths((k,) * a))
    tableaux = [tableau(a, k, p) for p in all_paths]
    keys = {tuple(sorted(t.items())) for t in tableaux}
    assert len(keys) == len(all_paths) and all(map(is_standard, tableaux))  # D, injective
    swaps = 0
    for path, t in zip(all_paths, tableaux):
        product, f = Fraction(1), factors(t, k)
        for r, q in f:
            h = q[0] - r
            assert distance(t, r, q, k) >= 2
            value = pair_product(t, r, q, k)
            assert value == Fraction(h, h + 1) * f[r, q]  # A
            product *= value
        assert factorial(a) ** k * product == prod(f.values())  # B
        assert a == 1 or product != prod(f.values())
        inverse = {e: b for b, e in t.items()}
        for x in range(a * k - 1):
            p, q = inverse[x], inverse[x + 1]
            if not (p[0] < q[0] and q[1] < p[1]):
                continue
            swaps += 1
            u = dict(t)
            u[p], u[q] = x + 1, x
            d = (p[1] - p[0]) - (q[1] - q[0])
            g = factors(u, k)
            assert g[p[0], q] == Fraction(d, d - 1) and f[p[0], q] == Fraction(d + 1, d)  # C
            assert all(f[b] == g[b] for b in f if b != (p[0], q))
            i = a * k - 1 - (x + 1)
            other = path[:i] + (path[i + 1], path[i]) + path[i + 2:]
            assert other in all_paths and tableau(a, k, other) == u  # D
    print(f"{a} x {k}: {len(tableaux)} tableaux, {swaps} exchanges")


if __name__ == "__main__":
    for shape in [(1, 3), (3, 1), (2, 2), (2, 3), (3, 2), (2, 4), (4, 2), (2, 5), (3, 3), (3, 4), (4, 3)]:
        check(*shape)

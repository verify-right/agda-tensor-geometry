"""Exact-Fraction sanity check of the finite Crofton price (PF-C stage 1).

Sites are rational points in the plane.  Rays are perpendiculars of pair
differences plus the axes, with antipodes, sorted by orientation using only
Fraction arithmetic.  On each open sector the sites are sorted by projection
onto the interior ray A+B.  The price is the sum over sectors of
  (1/4) <p_{j+1}-p_j, J(a-b)> * log2 r_j        (a,b unit boundary rays, ccw)
where r_j is the rank of the prefix cut.  Unit rays need square roots, so the
script uses floats only for the final comparison with the closed forms.
"""
from fractions import Fraction as F
from itertools import combinations
from math import atan2, hypot, log2, pi, cos, sin


def cross(x, y): return x[0] * y[1] - x[1] * y[0]
def dot(x, y): return x[0] * y[0] + x[1] * y[1]
def sub(x, y): return (x[0] - y[0], x[1] - y[1])
def neg(x): return (-x[0], -x[1])
def upper(x): return x[1] > 0 or (x[1] == 0 and x[0] > 0)
def J(x): return (-x[1], x[0])
def norm(x): return hypot(float(x[0]), float(x[1]))


def rays(sites):
    r = [(F(1), F(0)), (F(0), F(1))]
    for p, q in combinations(sites, 2):
        d = sub(p, q)
        if d != (0, 0):
            r.append((-d[1], d[0]))
    up = [x if upper(x) else neg(x) for x in r]
    # sort by angle in [0, pi): cross-product comparison only
    from functools import cmp_to_key
    up.sort(key=cmp_to_key(lambda x, y: -1 if cross(x, y) > 0 else (1 if cross(x, y) < 0 else 0)))
    full = up + [neg(x) for x in up]
    merged = []
    for x in full:
        if not merged or cross(merged[-1], x) != 0 or dot(merged[-1], x) < 0:
            merged.append(x)
    return merged


def sectors(sites):
    rs = rays(sites)
    return [(rs[i], rs[(i + 1) % len(rs)]) for i in range(len(rs))]


def price(sites, rank):
    """rank(k, order) = rank of the cut after the first k sites of `order`."""
    total = 0.0
    for A, B in sectors(sites):
        m = (A[0] + B[0], A[1] + B[1])
        if m == (0, 0):  # antipodal rays: use J(A)
            m = J(A)
        order = sorted(range(len(sites)), key=lambda i: dot(m, sites[i]))
        a = (float(A[0]) / norm(A), float(A[1]) / norm(A))
        b = (float(B[0]) / norm(B), float(B[1]) / norm(B))
        Jab = J((a[0] - b[0], a[1] - b[1]))
        for k in range(1, len(sites)):
            d = sub(sites[order[k]], sites[order[k - 1]])
            w = (float(d[0]) * Jab[0] + float(d[1]) * Jab[1]) / 4
            assert w >= -1e-12
            total += w * log2(rank(k, order))
    return total


def numeric(sites, rank, n=20000):
    tot = 0.0
    for t in range(n):
        th = (t + .5) * 2 * pi / n
        u = (cos(th), sin(th))
        order = sorted(range(len(sites)), key=lambda i: u[0] * float(sites[i][0]) + u[1] * float(sites[i][1]))
        for k in range(1, len(sites)):
            d = sub(sites[order[k]], sites[order[k - 1]])
            tot += (u[0] * float(d[0]) + u[1] * float(d[1])) * log2(rank(k, order)) * 2 * pi / n / 4
    return tot


if __name__ == "__main__":
    # two-site wire, rank 3: price = |p-q| log2 3
    S = [(F(0), F(0)), (F(3), F(4))]
    r = lambda k, o: 3
    print("wire", price(S, r), 5 * log2(3))
    # diagonal tensor of rank q on a triangle: every cut has rank q
    T = [(F(0), F(0)), (F(4), F(0)), (F(0), F(3))]
    q = lambda k, o: 5
    print("triangle diagonal", price(T, q), numeric(T, q), "perimeter/2*log5 =", 6 * log2(5))
    # square, rank of prefix cut min(k, m-k) * q
    Sq = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    rk = lambda k, o: 2 ** min(k, 4 - k)
    print("square", price(Sq, rk), numeric(Sq, rk))
    # diagonal: mean width * log q ; perimeter/pi of the hull. compare triangle: 
    print("triangle width", 12 / pi)

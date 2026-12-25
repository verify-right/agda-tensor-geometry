"""Four sites, all cut ranks equal: per direction m the sector sum of cut weights is
width(m) = max<m,.> - min<m,.>.  The cyclic edge sum  sum |<m,e_i>|  (e_i = p-q, q-s, s-t, p-t)
equals 2*width(m) exactly when the values <m,p>,<m,q>,<m,s>,<m,t> are unimodal around the cycle.
Exact rationals; directions m on a rational grid."""
from fractions import Fraction as F
from itertools import product

def check(name, P):
    bad = 0; tot = 0
    for a, b in product(range(-12, 13), repeat=2):
        if (a, b) == (0, 0): continue
        m = (F(a), F(b))
        v = [m[0]*x + m[1]*y for x, y in P]
        width = max(v) - min(v)
        cyc = abs(v[0]-v[1]) + abs(v[1]-v[2]) + abs(v[2]-v[3]) + abs(v[3]-v[0])
        tot += 1
        if cyc != 2*width: bad += 1
    print(f"{name:34s} directions failing cyclic = 2*width: {bad}/{tot}")

check("unit square p,q,s,t cyclic",      [(0,0),(1,0),(1,1),(0,1)])
check("unit square, crossed order",      [(0,0),(1,1),(1,0),(0,1)])
check("triangle + interior point (t)",   [(0,0),(4,0),(0,4),(1,1)])
check("triangle + interior, t between",  [(0,0),(1,1),(4,0),(0,4)])
check("convex quadrilateral",            [(0,0),(3,0),(4,2),(1,3)])

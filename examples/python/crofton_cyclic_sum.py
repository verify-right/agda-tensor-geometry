"""Cyclic edge sum for n sites in a sector direction m (exact rationals).
For values v_i = <m,p_i> around the cycle, sum |v_i - v_{i+1}| = 2(max-min)  iff  v is cyclically unimodal
(one ascent run, one descent run).  Convex position in cyclic order => unimodal for every m;
crossed order / interior point => fails; hull of non-convex position has half-perimeter instead."""
from fractions import Fraction as F
from itertools import product

def unimodal(v):
    n = len(v)
    # count sign changes of nonzero differences cyclically
    d = [v[(i+1) % n] - v[i] for i in range(n)]; d = [x for x in d if x != 0]
    return sum(1 for i in range(len(d)) if (d[i] > 0) != (d[i-1] > 0)) <= 2

def cross(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])
def convex_ccw(P):
    n = len(P); return all(cross(P[i], P[(i+1) % n], P[(i+2) % n]) > 0 for i in range(n))

def check(name, P):
    uni_fail = sum_fail = tot = mism = 0
    n = len(P)
    for a, b in product(range(-9, 10), repeat=2):
        if (a, b) == (0, 0): continue
        v = [a*x + b*y for x, y in P]; tot += 1
        cyc = sum(abs(v[i] - v[(i+1) % n]) for i in range(n)); ok = cyc == 2*(max(v)-min(v))
        u = unimodal(v)
        sum_fail += not ok; uni_fail += not u; mism += (ok != u)
    print(f"{name:28s} convex_ccw={convex_ccw(P)!s:5} not-unimodal={uni_fail}/{tot} sum!=2span={sum_fail}/{tot} (unimodal<=>sum: mismatches {mism})")

check("pentagon ccw", [(0,0),(4,0),(6,3),(3,6),(-1,3)])
check("hexagon ccw", [(0,0),(2,-1),(4,0),(4,2),(2,3),(0,2)])
check("pentagon crossed", [(0,0),(6,3),(4,0),(3,6),(-1,3)])
check("square + interior pt", [(0,0),(4,0),(4,4),(0,4),(2,1)])
check("triangle + interior", [(0,0),(4,0),(0,4),(1,1)])

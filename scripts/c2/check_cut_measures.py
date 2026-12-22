"""Candidate termination measures for the cut tree of Eto A.9, tested on
random planar sets. Z+- = (Z & closed side) + C, as in Arithmetic.FiniteHullBound.CutWitness;
Y+- = (Z & open side) + {e1,e2} as in Eto A.9.

Findings printed:
  |Z+-| >= |Z|            (child mask cardinality does not decrease)
  #hull vertices of Z+- > #hull vertices of Z   (vertex count can increase)
  |Y+-| <= |Z| - 1        (always, by A.9)
"""
import random
from fractions import Fraction as F

def cross(o, a, b): return (a[0]-o[0])*(b[1]-o[1]) - (a[1]-o[1])*(b[0]-o[0])

def hull(pts):
    pts = sorted(set(pts))
    if len(pts) < 3: return pts
    lo, up = [], []
    for p in pts:
        while len(lo) >= 2 and cross(lo[-2], lo[-1], p) <= 0: lo.pop()
        lo.append(p)
    for p in reversed(pts):
        while len(up) >= 2 and cross(up[-2], up[-1], p) <= 0: up.pop()
        up.append(p)
    return lo[:-1] + up[:-1]

def cut(Z, a, b):
    f = lambda p: cross(a, b, p)
    pos = [p for p in Z if f(p) > 0]; neg = [p for p in Z if f(p) < 0]
    on = [p for p in Z if f(p) == 0]
    C = []
    for p in pos:
        for q in neg:
            t = F(f(p)) / (f(p) - f(q))
            C.append((p[0] + t*(q[0]-p[0]), p[1] + t*(q[1]-p[1])))
    C = list(set(C))
    return pos, neg, on, C

random.seed(7)
big = vert = ybad = trials = 0
example = None
for _ in range(4000):
    Z = list({(F(random.randint(0, 8)), F(random.randint(0, 8))) for _ in range(random.randint(4, 8))})
    if len(hull(Z)) < 3 or len(Z) < 4: continue
    for a in Z:
        for b in Z:
            if a >= b: continue
            pos, neg, on, C = cut(Z, a, b)
            if not pos or not neg: continue
            trials += 1
            Zp, Zm = pos + on + C, neg + on + C
            Zp, Zm = list(set(Zp)), list(set(Zm))
            if len(Zp) >= len(Z) or len(Zm) >= len(Z): big += 1
            if len(hull(Zp)) > len(hull(Z)) or len(hull(Zm)) > len(hull(Z)):
                vert += 1
                if example is None: example = (sorted(Z), a, b)
            K = on + C
            ext = sorted(K)
            e1, e2 = ext[0], ext[-1]
            if len(set(pos + [e1, e2])) > len(Z) - 1 or len(set(neg + [e1, e2])) > len(Z) - 1:
                ybad += 1
print("cuts tested:", trials)
print("child mask |Z+-| >= |Z| in", big)
print("hull vertex count of a child exceeds the parent's in", vert, "e.g.", example)
print("violations of |Y+-| <= |Z|-1:", ybad)

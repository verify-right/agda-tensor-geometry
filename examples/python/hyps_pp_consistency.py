"""Consistency test for Arithmetic.A10AllFinal6.Hyps++ at small point sets on the line y = cy.
Model: delta(Z) = width of Z (max x - min x, 0 for <= 1 point), price P = delta (price-eq).
Checks: leaf delta{x}=0, mono, pair-wire (|pq| <= delta{p,q}), flat<= (price Z <= w Z),
cut-sub for cuts WITH a common point (Cut+: Z subset Z' u Z-, common z in both).
Also reproduces the contradiction of the OLD record: cut-sub for the cut {p,q} = {p} u {q}
(no common point) gives delta{p,q} <= 0, contradicting pair-wire. Cut+ excludes it."""
import itertools, random
w = lambda Z: 0 if len(Z) < 2 else max(Z) - min(Z)
d = w
pts = [0, 1, 2, 3, 5]
subsets = [frozenset(c) for n in range(0, 4) for c in itertools.combinations(pts, n)]
bad = []
for Z in subsets:
    if len(Z) == 1 and d(Z) != 0: bad.append(("leaf", Z))
    if d(Z) > w(Z): bad.append(("flat", Z))
    for p, q in itertools.combinations(Z, 2):
        if abs(p - q) > d(frozenset({p, q})): bad.append(("pair-wire", p, q))
    for Y in subsets:
        if Z <= Y and d(Z) > d(Y): bad.append(("mono", Z, Y))
for Z1 in subsets:
    for Z2 in subsets:
        Z = Z1 | Z2
        if (Z1 & Z2) and w(Z1) + w(Z2) <= w(Z) and d(Z) > d(Z1) + d(Z2): bad.append(("cut-sub+", Z1, Z2))
print("violations of repaired laws:", bad)
old = [(p, q) for p, q in itertools.combinations(pts, 2) if d(frozenset({p})) + d(frozenset({q})) < d(frozenset({p, q}))]
print("old cut-sub (no common point) fails at pairs:", old[:3], "(expected nonempty)")
assert not bad and old

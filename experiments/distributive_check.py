"""Check: an arrangement of subspaces of F_2^d has H^{-s} = 0 for all s ≥ 1 iff it generates a distributive lattice."""
import itertools, random
from arrangement_homology import homology
d = 3; p = 2
vecs = [v for v in itertools.product(range(2), repeat=d) if any(v)]
def span(S):
    out = {tuple([0]*d)}
    for v in S:
        out |= {tuple((a+b)%2 for a,b in zip(u,v)) for u in out}
    return frozenset(out)
subs = sorted({span(S) for k in range(d+1) for S in itertools.combinations(vecs, k)}, key=len)
def basis(W):
    B=[]; cur={tuple([0]*d)}
    for v in sorted(W):
        if v not in cur: B.append(list(v)); cur=span([tuple(b) for b in B])
    return B
join=lambda a,b: span(a|b); meet=lambda a,b: a&b
def generated(gens):
    L=set(gens)|{frozenset({tuple([0]*d)}), span(vecs)}
    while True:
        new={f(a,b) for a in L for b in L for f in (join,meet)}|L
        if new==L: return L
        L=new
def distributive(L):
    return all(meet(a,join(b,c))==join(meet(a,b),meet(a,c)) for a in L for b in L for c in L)
random.seed(1); bad=0; tested=0
for n in (2,3,4):
    for _ in range(150):
        arr=[random.choice(subs) for _ in range(n)]
        h=homology([basis(W) for W in arr], d, 2)
        acyc=all(x==0 for x in h[1:])
        dist=distributive(generated(arr))
        tested+=1
        if acyc!=dist: bad+=1; print("mismatch", [sorted(W) for W in arr], h, dist)
print("tested", tested, "mismatches", bad)

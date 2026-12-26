"""Nullity-2-2-2 over F2: all 16x16 pairs of 2x2 matrices, g∘f.
Checks nullity(g f) + corr = nullity g + nullity f with corr = (δg+δf) - δ(gf) >= 0 (Sylvester)."""
from itertools import product
def mul(g,f): return tuple(tuple(sum(g[i][k]*f[k][j] for k in range(2))%2 for j in range(2)) for i in range(2))
def nul(m): return sum(1 for v in product((0,1),repeat=2) if all(sum(m[i][j]*v[j] for j in range(2))%2==0 for i in range(2)))
def lg(n): return n.bit_length()-1
Ms=[((a,b),(c,d)) for a,b,c,d in product((0,1),repeat=4)]
hist={}
for g in Ms:
    for f in Ms:
        c=lg(nul(g))+lg(nul(f))-lg(nul(mul(g,f)))
        assert c>=0
        hist[c]=hist.get(c,0)+1
print("corr histogram over 256 pairs:",dict(sorted(hist.items())))

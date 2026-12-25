# Numeric check of the integer separation lemma (ATG-crofton-reviewed.md, section 3).
from math import gcd
from itertools import product
def fac(n):
    f={};p=2
    while n>1:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    return f
def gen(n,m):
    d=gcd(n,m); n//=d; m//=d
    g={}
    for p,e in fac(n).items(): g[p]=g.get(p,0)+e
    for p,e in fac(m).items(): g[p]=g.get(p,0)-e
    return n,m,g
bad=0
for ms in product(range(1,9),repeat=1):
  gens=[gen(n,m) for n in range(2,13) for m in range(1,n) ]
  primes=sorted({p for _,_,g in gens for p in g})
  B=max(sum(abs(v) for v in g.values()) for _,_,g in gens)
  N=2**B*max(m for _,m,_ in gens)+1
  k={p:(p**N).bit_length()-1 for p in primes}
  for n,m,g in gens:
    assert n**N>2**B*m**N
    L=sum(k[p]*v for p,v in g.items())
    gp=sum(v for v in g.values() if v>0)
    assert n**N < 2**(L+gp)*m**N   # strict upper bound (p^N < 2^(k+1) used on numerator only gives +gp after cancel)
    if L<=0: bad+=1
print("N bits",N.bit_length(),"nonpositive L:",bad)

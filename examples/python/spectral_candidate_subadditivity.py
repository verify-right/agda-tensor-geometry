#!/usr/bin/env python3
"""Test the candidate spectral point phi(t) = prod_i rank_i(t)^(m_i), i.e. 2^F for the cut-rank Crofton
price, with sum(m_i) = 1 (needed for phi<n> = n).  phi is monotone and multiplicative.  A spectral
certificate needs phi(s+t) <= phi(s)+phi(t) (direct sum).  Rank vectors add under direct sum, so the test
needs only rank vectors of actual tensors: EPR(0,1) = (2,2,1), EPR(1,2) = (1,2,2), their sum = (3,4,3).
By Holder, sum_j prod_i a_ij^m_i <= prod_i (sum_j a_ij)^m_i when sum m_i = 1: the candidate is SUPERadditive.
Exact check for m = (1/4,1/2,1/4): square both sides' 4th powers.
"""
from fractions import Fraction as Q
import random, itertools

def phi(m, r): 
    v = 1.0
    for mi, ri in zip(m, r): v *= ri ** float(mi)
    return v

m = (Q(1,4), Q(1,2), Q(1,4)); s = (2,2,1); t = (1,2,2); st = tuple(a+b for a,b in zip(s,t))
print("phi(s)+phi(t) =", phi(m,s)+phi(m,t), " phi(s+t) =", phi(m,st))
# exact: phi(s)=2^(3/4), phi(t)=2^(3/4), phi(s+t)=3^(1/2)*4^(1/2)=2*sqrt3.  (2*2^(3/4))^4 = 2^7 = 128 ; (2*sqrt3)^4 = 144
assert (2*2**0.75)**4 < 144 + 1e-9 and 2**7 < 144
print("exact: (phi(s)+phi(t))^4 = 128 < 144 = phi(s+t)^4  -> not subadditive")
# random search over simplex weights with 3 distinct cuts, small rank vectors
rng = random.Random(0); worst = 0
for _ in range(20000):
    w = [rng.randint(0,8) for _ in range(3)]
    if sum(w)==0: continue
    mm = [Q(x, sum(w)) for x in w]
    a = tuple(rng.randint(1,5) for _ in range(3)); b = tuple(rng.randint(1,5) for _ in range(3))
    ab = tuple(x+y for x,y in zip(a,b))
    worst = max(worst, phi(mm,ab)/(phi(mm,a)+phi(mm,b)))
print("max phi(s+t)/(phi(s)+phi(t)) over random rank vectors:", worst, "(>1 means violation)")
# single cut m=(1,0,0) is additive (equality); fractional single-cut exponents are subadditive
print("single cut:", phi((1,0,0),(3,4,3)), "=", phi((1,0,0),(2,2,1))+phi((1,0,0),(1,2,2)))

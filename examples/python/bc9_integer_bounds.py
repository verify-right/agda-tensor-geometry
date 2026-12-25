"""Exact-integer check of BC-9 bounds. |B|<=H, H>=1, B is n x r (n,r>=1), G = B^T B.
  det A ^2        <= (k H^2)^k            (A k x k, |A|<=H; Hadamard)
  adj A entry ^2  <= (k H^2)^k            (unit row has norm 1 <= k H^2)
  |G ab|          <= n H^2
  adj G entry ^2  <= (r (n H^2)^2)^r  =: S
  |Q ij|          <= r^2 H^2 a   whenever S <= a^2,  Q = B adj(G) B^T."""
import random
from math import isqrt
def det(M):
    n=len(M)
    if n==0: return 1
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(n))
def adj(M):
    n=len(M)
    return [[(-1)**(i+j)*det([r[:i]+r[i+1:] for k,r in enumerate(M) if k!=j]) for j in range(n)] for i in range(n)]
def mul(A,B): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
random.seed(9)
for _ in range(400):
    n,r=random.randint(1,4),random.randint(1,3); H=random.randint(1,4)
    B=[[random.randint(-H,H) for _ in range(r)] for _ in range(n)]
    S=(n*H*H)
    if n==r: assert det(B)**2<=(n*H*H)**n
    Ad=adj(B) if n==r else None
    if Ad: assert all(x*x<=(n*H*H)**n for row in Ad for x in row)
    G=mul([list(c) for c in zip(*B)],B)
    assert all(abs(x)<=n*H*H for row in G for x in row)
    AG=adj(G); Sb=(r*(n*H*H)**2)**r
    assert all(x*x<=Sb for row in AG for x in row)
    a=isqrt(Sb-1)+1 if Sb>0 else 0
    Q=mul(mul(B,AG),[list(c) for c in zip(*B)])
    assert all(abs(x)<=r*r*H*H*a for row in Q for x in row)
print("ok")

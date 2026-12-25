"""Exact check of BC-5: A (m x n, |A|<=H, rank n via a nonzero n x n row minor)
equals X.Y with |X|<=1 (Y = n selected rows, |Y|<=H); and, transposed, A = C.Z with C = m selected
columns of A (|C|<=H) and |Z|<=1."""
import itertools, random
from fractions import Fraction
def det(M):
    n=len(M)
    if n==0: return Fraction(1)
    M=[[Fraction(v) for v in r] for r in M]; d=Fraction(1)
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]!=0),None)
        if p is None: return Fraction(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for i in range(c+1,n):
            f=M[i][c]/M[c][c]; M[i]=[a-f*b for a,b in zip(M[i],M[c])]
    return d
def factor(A):
    m,k=len(A),len(A[0])
    sel=lambda p:[A[i] for i in p]
    p=max(itertools.product(range(m),repeat=k),key=lambda p:abs(det(sel(p))))
    d=det(sel(p))
    if d==0: return None
    S=sel(p); X=[]
    for r in range(m):
        row=[]
        for i in range(k):
            S2=[x[:] for x in S]; S2[i]=A[r]; row.append(det(S2)/d)
        X.append(row)
    return X,S
random.seed(5); n=0
for _ in range(300):
    m,k=random.randint(1,5),random.randint(1,3); H=random.randint(1,4)
    A=[[random.randint(-H,H) for _ in range(k)] for _ in range(m)]
    f=factor(A)
    if f is None: continue
    X,S=f
    assert all(abs(x)<=1 for r in X for x in r) and all(abs(x)<=H for r in S for x in r)
    assert all(sum(X[r][i]*S[i][c] for i in range(k))==A[r][c] for r in range(m) for c in range(k))
    At=[list(c) for c in zip(*A)]; g=factor(At)   # transposed form
    if g is not None:
        Z,C=g   # At = Z.C ; A = C^T Z^T
        Ct=[list(c) for c in zip(*C)]; Zt=[list(c) for c in zip(*Z)]
        assert all(sum(Ct[r][j]*Zt[j][c] for j in range(len(Zt)))==A[r][c] for r in range(m) for c in range(k))
        assert all(abs(x)<=H for r in Ct for x in r) and all(abs(x)<=1 for r in Zt for x in r)
    n+=1
print("BC-5 verified on",n,"instances")

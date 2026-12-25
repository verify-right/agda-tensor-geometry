# Sanity check over GF(p): rank(A⊗B − A'⊗B') <= r*q + n*s when rank(A−A')<=r, rank(B−B')<=s.
import random, itertools
def rank(M,p):
    M=[r[:] for r in M]; rk=0
    for c in range(len(M[0]) if M else 0):
        piv=next((i for i in range(rk,len(M)) if M[i][c]%p),None)
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]; inv=pow(M[rk][c],-1,p)
        M[rk]=[x*inv%p for x in M[rk]]
        for i in range(len(M)):
            if i!=rk and M[i][c]%p:
                f=M[i][c]; M[i]=[(x-f*y)%p for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk
def kron(A,B): return [[a*b for a in ra for b in rb] for ra in A for rb in B]
def sub(A,B,p): return [[(x-y)%p for x,y in zip(r,s)] for r,s in zip(A,B)]
def rnd(m,n,p): return [[random.randrange(p) for _ in range(n)] for _ in range(m)]
random.seed(1)
for t in range(3000):
    p=random.choice([2,3,5]); m,n,pp,q=[random.randint(1,4) for _ in range(4)]
    A,B=rnd(m,n,p),rnd(pp,q,p); A2,B2=rnd(m,n,p),rnd(pp,q,p)
    if random.random()<.7:
        A2=[[ (A[i][j]-sum(random.randrange(p)*random.randrange(p) for _ in range(1)))%p for j in range(n)] for i in range(m)]
    r,s=rank(sub(A,A2,p),p),rank(sub(B,B2,p),p)
    assert rank(sub(kron(A,B),kron(A2,B2),p),p)<=r*q+n*s
print("ok")

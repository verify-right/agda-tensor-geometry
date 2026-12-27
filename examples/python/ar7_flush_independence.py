# Greedy flush over F_p: columns chosen so that l_i(u)=q_it(res_i u)!=0 for every active block i.
# Check: columns u_0..u_{t-1} (t <= max r) are independent, and the extension by coordinate vectors is a basis.
import random, itertools
p=5; d=4
def dot(a,b): return sum(x*y for x,y in zip(a,b))%p
def inv(x): return pow(x,p-2,p)
def rank(rows):
    M=[r[:] for r in rows]; rk=0
    for c in range(d):
        piv=next((i for i in range(rk,len(M)) if M[i][c]%p),None)
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]; iv=inv(M[rk][c]); M[rk]=[x*iv%p for x in M[rk]]
        for i in range(len(M)):
            if i!=rk and M[i][c]%p:
                f=M[i][c]; M[i]=[(x-f*y)%p for x,y in zip(M[i],M[rk])]
        rk+=1
    return rk
def trial():
    n=random.randint(1,3); r=[random.randint(0,d) for _ in range(n)]
    q=[[[random.randrange(p) for _ in range(d)] for _ in range(r[i])] for i in range(n)]
    st=[[] for _ in range(n)]  # list of [q,w]
    us=[]; T=max(r)
    for t in range(T):
        act=[i for i in range(n) if t<r[i]]
        def res(i,u):
            v=u[:]
            for (qs,w) in st[i]:
                c=dot(qs,u); v=[(a-c*b)%p for a,b in zip(v,w)]
            return v
        cands=[u for u in itertools.product(range(p),repeat=d)]
        random.shuffle(cands)
        for u in cands:
            u=list(u)
            if all(dot(q[i][t],res(i,u))%p for i in act): break
        else: return None
        for i in act:
            ru=res(i,u); l=dot(q[i][t],ru); w=[x*inv(l)%p for x in ru]
            for s in st[i]:
                c=dot(q[i][t],s[1]); s[1]=[(a-c*b)%p for a,b in zip(s[1],w)]
            st[i].append([q[i][t],w])
        us.append(u)
    if rank(us)!=len(us): return False
    E=[[1 if i==j else 0 for j in range(d)] for i in range(d)]
    cur=us[:]
    for e in E:
        if rank(cur+[e])>len(cur): cur.append(e)
    return len(cur)==d and rank(cur)==d
res=[trial() for _ in range(1500)]
print("tested",sum(x is not None for x in res),"independent+complete",sum(x is True for x in res),"fail",sum(x is False for x in res))

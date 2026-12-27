# Greedy flush over F_p, d=3, two blocks with r=(2,1) (c_+ = 2, R = 3). Scalars 0..c_+ in F_p need c_+ < p.
# For every p in {3,5,7} and random block data: run the greedy with the scalar list 0..c_+ only (moment-free,
# ray search v + s*w), check columns independent and completion by coordinate vectors is a basis.
import random, itertools
d=3
def run(p, trials=300):
    inv=lambda x: pow(x,p-2,p)
    dot=lambda a,b: sum(x*y for x,y in zip(a,b))%p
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
    ok=stuck=valid=0
    for _ in range(trials):
        r=[2,1]
        q=[[[random.randrange(p) for _ in range(d)] for _ in range(ri)] for ri in r]
        if any(rank(qi)<len(qi) for qi in q): continue  # dual vectors exist only for independent rows
        st=[[],[]]; us=[]; fail=False
        for t in range(max(r)):
            act=[i for i in range(2) if t<r[i]]
            def res(i,u):
                v=u[:]
                for (qs,w) in st[i]:
                    c=dot(qs,u); v=[(a-c*b)%p for a,b in zip(v,w)]
                return v
            good=lambda u: all(dot(q[i][t],res(i,u)) for i in act)
            # ray search: v = 0, then v + s*w for s in 0..len(act), w ranging over coordinate-free candidates
            found=None
            for w in itertools.product(range(p),repeat=d):
                for s in range(len(act)+1):
                    u=[s*x%p for x in w]
                    if s<p and good(u): found=u; break
                if found: break
            if found is None: fail=True; break
            u=found
            for i in act:
                ru=res(i,u); l=dot(q[i][t],ru); w=[x*inv(l)%p for x in ru]
                for s in st[i]:
                    c=dot(q[i][t],s[1]); s[1]=[(a-c*b)%p for a,b in zip(s[1],w)]
                st[i].append([q[i][t],w])
            us.append(u)
        valid+=1
        if fail: stuck+=1; continue
        cur=us[:]
        for i in range(d):
            e=[int(i==j) for j in range(d)]
            if rank(cur+[e])>len(cur): cur.append(e)
        ok+= (rank(us)==len(us) and len(cur)==d and rank(cur)==d)
    return ok,stuck,valid
for p in (3,5,7): print("p =",p,"(independent+basis, stuck, valid trials) =",run(p))

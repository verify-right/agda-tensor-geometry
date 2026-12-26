# Tests the step hypothesis Lam(m) <= Lam(m+1) of Arithmetic.PrimeWeightRank.Lam-mono
# for candidate prime weights lam with lam(p) >= 1.
import math
def fac(n):
    f={};p=2
    while n>1:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    return f
def Lam(n,lam): return sum(e*lam(p) for p,e in fac(n).items())
cands={
 "const1": lambda p:1,
 "ceil_log2": lambda p:math.ceil(math.log2(p)),
 "floor_log2+1": lambda p:math.floor(math.log2(p))+1,
 "log2": lambda p:math.log2(p),
 "round(log2,2dec)": lambda p:round(math.log2(p),2),
}
for name,lam in cands.items():
    bad=[m for m in range(1,2000) if Lam(m,lam)>Lam(m+1,lam)+1e-12]
    print(name,"first failures:",bad[:6])
# any prime-weight function with Lam(15)<=Lam(16), Lam(8)<=Lam(9), Lam(4)<=Lam(5), Lam(2)<=Lam(3):
# 3l2<=2l3, l3+l5<=4l2, 2l2<=l5, l2<=l3  => with l2>=1: l3>=1.5 l2, l5>=2 l2, l3+l5<=4 l2 => ok only if l3<=2 l2.
print("integer lam(2)=1: l3 in [1.5,2] has no integer; l2=2: l3=3 or 4, l5>=4, l3+l5<=8: (3,4),(3,5),(4,4) feasible")

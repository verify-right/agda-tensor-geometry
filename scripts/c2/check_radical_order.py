"""Sign table for a + b*sqrt(d) (d>0 rational, nonsquare) decided by rationals only.
NN(a,b) = T1 or T2 with T1: a>=0 and a^2>=d b^2 ; T2: b>=0 and d b^2>=a^2.
Checks: agreement with the real sign, closure under + and *, totality, sqrt-monotone."""
import random, math
from fractions import Fraction as F
def nn(a,b,d): return (a>=0 and a*a>=d*b*b) or (b>=0 and d*b*b>=a*a)
def real(a,b,d): return a+b*math.sqrt(d)
random.seed(1)
def r(): return F(random.randint(-9,9),random.randint(1,5))
bad=0
for _ in range(200000):
    d=random.choice([F(2),F(3),F(6),F(1,2),F(5,3)])
    a,b,c,e=r(),r(),r(),r()
    x=(a,b);y=(c,e)
    if abs(real(a,b,d))>1e-9 and nn(a,b,d)!=(real(a,b,d)>0): bad+=1
    if not(nn(a,b,d) or nn(-a,-b,d)): bad+=1
    if nn(a,b,d) and nn(c,e,d):
        if not nn(a+c,b+e,d): bad+=1
        if not nn(a*c+d*b*e,a*e+b*c,d): bad+=1
        # sqrt-monotone: x^2<=y^2 => x<=y
        s=lambda p,q:(p*p+d*q*q,2*p*q)
        X=s(a,b);Y=s(c,e)
        if nn(Y[0]-X[0],Y[1]-X[1],d) and not nn(c-a,e-b,d): bad+=1
print("violations",bad)

# Exact check of BC-6 spanning on A=[[1,2,3]]: every integer v in a box with A v = 0 is an integer combination of
# K=[(-2,1,0),(-3,0,1)] (coefficients are v[1], v[2]).
import itertools
A=[1,2,3]; K=[(-2,1,0),(-3,0,1)]
for v in itertools.product(range(-6,7),repeat=3):
    if sum(a*x for a,x in zip(A,v))==0:
        c=(v[1],v[2])
        assert tuple(c[0]*K[0][i]+c[1]*K[1][i] for i in range(3))==v
print("ok")

# Independence: rows of K are linearly independent (rank 2); c·K = 0 implies c = 0.
for c in itertools.product(range(-5,6),repeat=2):
    if all(sum(c[r]*K[r][i] for r in range(2))==0 for i in range(3)):
        assert c==(0,0)
# Denominator clearing: rational solution x of A x = 0 is (integer combination of K)/d.
from fractions import Fraction
from math import prod
x=[Fraction(-7,6),Fraction(1,3),Fraction(1,3)]  # 1*(-7/6)+2/3+1 = 1/2 ... adjust
x=[Fraction(-2,3)*1-Fraction(3,5)*1, Fraction(1,3), Fraction(1,5)]
assert sum(a*xi for a,xi in zip(A,x))==0
D=prod(xi.denominator for xi in x); v=[xi*D for xi in x]
assert all(t.denominator==1 for t in v) and sum(a*t for a,t in zip(A,v))==0
print("ok2")

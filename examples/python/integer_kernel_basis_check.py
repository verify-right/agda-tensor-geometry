# Exact check of BC-6 spanning on A=[[1,2,3]]: every integer v in a box with A v = 0 is an integer combination of
# K=[(-2,1,0),(-3,0,1)] (coefficients are v[1], v[2]).
import itertools
A=[1,2,3]; K=[(-2,1,0),(-3,0,1)]
for v in itertools.product(range(-6,7),repeat=3):
    if sum(a*x for a,x in zip(A,v))==0:
        c=(v[1],v[2])
        assert tuple(c[0]*K[0][i]+c[1]*K[1][i] for i in range(3))==v
print("ok")

"""Random check of the ordered-field facts behind Arithmetic.EuclidLength.

Uses exact Fractions for vectors and the real square root only to produce the
witnesses; each asserted inequality is derived by the same steps as the Agda
proofs (Lagrange identity, monotone squaring), tested on the squared forms.
"""
import random
from fractions import Fraction as F

random.seed(1)
def r(): return F(random.randint(-9, 9), random.randint(1, 5))
def n2(v): return v[0]*v[0] + v[1]*v[1]
def dot(v, w): return v[0]*w[0] + v[1]*w[1]

for _ in range(20000):
    v, w = (r(), r()), (r(), r())
    # Lagrange identity
    cross = v[0]*w[1] - w[0]*v[1]
    assert n2(v)*n2(w) - dot(v, w)**2 == cross**2
    # squared form of Cauchy-Schwarz and of the triangle inequality:
    # with a,b >= 0, a^2 = |v|^2, b^2 = |w|^2, c^2 = |v+w|^2 we need c^2 <= (a+b)^2,
    # i.e. dot <= a*b, i.e. (when dot >= 0) dot^2 <= n2(v) n2(w).
    assert dot(v, w)**2 <= n2(v)*n2(w)
    vw = (v[0]+w[0], v[1]+w[1])
    assert n2(vw) == n2(v) + n2(w) + 2*dot(v, w)
    # blend: p - mix = v'(p - q), mix - q = u'(p - q) with u'+v'=1
    a, b = F(random.randint(0, 9)), F(random.randint(1, 9))
    u_, v_ = a/(a+b), b/(a+b)
    p, q = (r(), r()), (r(), r())
    mix = tuple(u_*p[i] + v_*q[i] for i in range(2))
    assert tuple(p[i]-mix[i] for i in range(2)) == tuple(v_*(p[i]-q[i]) for i in range(2))
    assert tuple(mix[i]-q[i] for i in range(2)) == tuple(u_*(p[i]-q[i]) for i in range(2))
print("ok")

"""R1: integer power comparison vs exp/log threshold test.
Setting (Eto Prop 5.5, two sites): F = d log rk, F(Y) <= m s < m F(X).
Certificate (A,B): exp(s/d) <= A/B < r.  Claim: rank rho of Y satisfies
 rho^d B^(dm) <= A^(dm)  <=>  rho B^m <= A^m  (d>0 integer or rational p/q: cross-multiply).
"""
import random
from fractions import Fraction as Fr
from decimal import Decimal as mpf, getcontext
import math
getcontext().prec = 60
def log(x): return mpf(x).ln()
class mp:
    @staticmethod
    def ceil(x): return math.ceil(x)
random.seed(1)
bad = 0; n = 0; near = 0
for _ in range(20000):
    r = random.randint(1, 12)
    d = Fr(random.randint(1, 6), random.randint(1, 4))
    # real threshold s < d log r, chosen near the threshold sometimes
    c = mpf(r) * (1 - mpf(10) ** -random.randint(1, 12) * mpf(random.random()))
    s = mpf(d.numerator) * log(c) / mpf(d.denominator)
    m = random.randint(1, 8)
    # certificate: any A/B with exp(s/d) <= A/B < r  (rational search)
    B = random.randint(1, 40)
    A = int(mp.ceil(c * B))           # smallest A with A/B >= c
    if not (A < B * r):
        continue                       # gap too small for this B: B must grow
    n += 1
    for rho in range(0, r ** m + 2) if r ** m < 60 else random.sample(range(0, r ** m + 2), 40):
        analytic = mpf(d.numerator) * log(mpf(rho)) / mpf(d.denominator) <= m * s if rho else True      # F(Y) <= m s
        # integer form with d=p/q: rho^p B^(p m) ... same p/q cancels: rho*B^m <= A^m
        integer = rho * B ** m <= A ** m
        if analytic and not integer:   # certificate must be sound
            bad += 1
        if integer and not analytic:
            near += 1                  # certificate is only sufficient (A/B >= c)
print("instances", n, "unsound", bad, "conservative-only", near)
# d-th power monotonicity on N
for x in range(0, 30):
    for y in range(0, 30):
        for e in range(1, 5):
            assert (x ** e <= y ** e) == (x <= y)
print("power reflection ok")

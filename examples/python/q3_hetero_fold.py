# Numerical check of the height/size accounting in Arithmetic.DyadicApproxKFoldHetero:
# N summands with leg sizes p_i <= 2^a, scaled by M <= 2^n copies, N <= 2^b:
#   (1) the middle leg size sum_i M p_i <= N * 2^(n+a) <= 2^(b+(n+a));
#   (2) the heterogeneous block-diagonal sum has leg sizes sum_i p_i (computed from the shapes alone).
import random
for _ in range(2000):
    n = random.randint(0, 6); a = random.randint(0, 6); N = random.randint(1, 20)
    b = (N - 1).bit_length()
    ps = [random.randint(1, 2 ** a) for _ in range(N)]
    M = random.randint(1, 2 ** n)
    mid = sum(M * p for p in ps)
    assert mid <= N * 2 ** (n + a) <= 2 ** (b + (n + a))
print("ok")

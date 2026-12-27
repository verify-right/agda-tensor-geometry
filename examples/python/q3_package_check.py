# Q3 U3 packaging: height of power-direct is Hn + (12 + 5(sigma+sigma')) n, and linear when B is linear.
import random
for _ in range(10000):
    Hn, n, sg, sp = (random.randint(0, 50) for _ in range(4))
    P = sg * n + sp * n
    H2 = (Hn + 0) + (n + (n + P))
    full = (H2 + ((n + (n + P)) + (n + (n + (n + P))))) + ((n + (n + (n + P))) + (n + (n + P)))
    assert full == Hn + (12 + 5 * sg + 5 * sp) * n
# Hj n j <= (C+K+2+sg+sp) n for j <= n, B j <= K j
for _ in range(10000):
    C, K, sg, sp, n = (random.randint(0, 20) for _ in range(5))
    for j in range(n + 1):
        Bj = random.randint(0, K * j)
        Hj = C * n + (Bj + ((j + sg * j) + (n + sp * n)))
        assert Hj <= (C + K + 2 + sg + sp) * n
print("ok")

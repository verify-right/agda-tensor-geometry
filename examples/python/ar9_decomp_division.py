# Checks c = (c//L)*L + c%L, c%L < L for small c, L >= 1 (used for counts w i = q i * L i + r i).
assert all(c == (c // L) * L + c % L and c % L < L for c in range(60) for L in range(1, 20))
# L = 0 fails: no q, r with c = q*0 + r and r <= 0 unless c = 0.
assert not all(any(c == q * 0 + r and r <= 0 for q in range(c + 1) for r in range(c + 1)) for c in range(1, 5))
print("ok")

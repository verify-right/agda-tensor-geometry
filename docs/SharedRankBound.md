# How much rank survives two errors?

Suppose a matrix of shared indices splits as Y = Z + G + E. The entries
of 2ᵇZ and 2⁻ᑫG are integers. The squared Frobenius energy of E is at
most e times that of Y, where 0 ≤ e < 1. How small can R = rank Z be?

[Shared.shared-bound](https://github.com/verify-right/agda-module-theory/blob/develop/src/Matrix/SharedRankBound.agda) gives a rational
certificate form of [OpenAI, *Arithmetic tensor geometry*, Theorem 2.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=6).
For natural b, q, d, n and rational e, t with t ≥ 0, check

    e ≤ t²(1 − e)                2ᵈ(1 + t)ⁿ ≤ 2^(qn).

Then d(1 − e)r ≤ (b + q)Rn, where r = rank Y. For positive n the
second check certifies d/n ≤ q − log₂(1 + t). The paper takes e = ε²
and t = ε/√(1 − ε²). Agda proves each certified inequality over ℚ.
Passing to the limiting real coefficient remains open.

For example, e = 1/5 allows t = 1/2. With q = 2 and b = 0, choose d = 4
and n = 3. The second check reads 54 ≤ 64, so R ≥ 8r/15.

## Why an identity block suffices

A crossing index must agree on both sides of the cut. Two crossing
indices of sizes 2 and 3 give six joint assignments. Fixing the internal
indices on each side leaves a 6 × 6 identity matrix. An assignment
with inconsistent copies gives a zero row or column.

[Product.entry](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/SharedIndexProduct.agda) multiplies the
individual equality tests in coordinates ordered by first occurrences
and then copies. The maps L and R give the expected extra coordinates
from the first occurrences. [shared-rank](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/SharedIdentityRank.agda)
allows arbitrary injective placements of consistent assignments.
Each side needs at least one internal assignment. The blocks have
disjoint entries, so [Blocks.select](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/SharedIdentity.agda)
finds one with error energy at most er.

On that block let B = I − E and s = rank B. Project orthogonally onto the
column space of B. The projection P has trace s, and the two terms in
I − B = (I − P) + (P − B) are orthogonal. Thus the error energy is at least
r − s. [kernel-retention](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/KernelRetention.agda) uses a Gram
inverse over ℚ, avoiding an orthonormal basis.

Choose a nonzero s-minor D of B. [MinorEnergy](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/MinorEnergy.agda)
bounds the restricted identity energy by s even if the row and column
sets differ. The restricted error energy is at most er ≤ t²s.
[relative-det](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/RelativeDeterminant.agda) uses Cauchy–Schwarz
and the determinant bound by mean squared energy to get |D| ≤ (1 + t)ˢ.
[dyadic-rank-bound](https://github.com/verify-right/agda-module-theory/blob/develop/src/Matrix/DyadicRankBound.agda) gives
2^(qs) ≤ 2^((b+q)R)|D|. Raising this inequality to n and the certificate
to s gives ds ≤ (b + q)Rn by [dyadic-exponent](https://github.com/verify-right/agda-module-theory/blob/develop/src/Matrix/DyadicExponent.agda).
Now use (1 − e)r ≤ s.

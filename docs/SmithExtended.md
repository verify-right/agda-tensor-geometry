# Smith prefixes for singular integer matrices

Fix a prime p. The Smith factors of a matrix are ordered by divisibility. Take their p-adic valuations, assigning ∞ to each zero factor. For example, diag(1,p,0) has profile (0,1,∞). Its prefix sums, starting with the empty prefix, are 0,0,1,∞.

[SmithExtended.profile∞](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithExtended.agda) indexes this sequence by natural numbers from zero. It pads all positions beyond the nonzero factors by ∞. The lemmas profile∞-agrees and profile∞-increasing relate it to the finite profile and prove that the exponents are nondecreasing.

## Why the product bound survives rank loss

Write gₖ(A) for the gcd of the k-rowed minors, taking zero when all vanish and one for the empty minor. The product of the first k Smith factors gives this divisor by [Richard Stanley, Smith normal form in combinatorics, Theorem 2.4](https://arxiv.org/pdf/1602.00166#page=3). The corresponding Agda divisibility laws are Integer.SmithDivisors.Divisors.divides and greatest.

For A of shape m × n and B of shape n × l, let Sₖ be the extended prefix sum. For k ≤ m and k ≤ l the result is

    Sₖ(A) + Sₖ(B) ≤ Sₖ(AB).

Cauchy–Binet expresses each product minor as a sum of products of minors. Thus gₖ(A)gₖ(B) divides gₖ(AB) by [SmithProduct.prefix-mul](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithProduct.agda). Taking valuations gives the inequality directly. If a divisor is zero, every multiple of it is zero, so the comparison reads ∞ ≤ ∞. If only the product loses rank, the right side is ∞. For example, diag(1,0) times diag(0,1) gives the zero matrix and the first prefix reads 0 + 0 ≤ ∞.

[RelativePositionSingular.prefix-inequality∞](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RelativePositionSingular.agda) takes Smith results for all three matrices. The finite-prefix-inequality theorem returns the ordinary integer comparison whenever all three ranks reach k. [RelativePositionMatrixBridge.prefix-inequality](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RelativePositionMatrixBridge.agda) specializes it to full rank. Only the finite triangle argument uses subtraction of prefix sums from total degrees.

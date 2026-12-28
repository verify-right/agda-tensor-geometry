# Incidence minors and rational block products

## Why deleting vertices preserves a determinant bound

Give every oriented edge a column with +1 at its destination and −1 at its source. A loop gives zero. Restrict a column to distinct selected vertices. If both endpoints remain or both disappear, its sum is zero. Otherwise exactly one signed entry survives.

[Matrix.IncidenceMinors.Column](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/IncidenceMinors.agda) asks for this alternative on **every** injective row selection. This makes the induction hypothesis available after deleting a row. The theorem `minors` applies to any integer matrix satisfying it. The specialization `incidence-minors` even allows repeated edges.

The empty determinant is one. If every selected column balances, the rows sum to zero. Replace the first row by this sum using a triangular matrix of determinant one. Otherwise, transpose and simultaneously permute the two indices to bring a nonbalancing column to the first row. The two permutation signs cancel. Laplace expansion has one surviving term, a signed smaller minor. This proves that every minor is −1, 0 or 1.

This is a constructive integer counterpart of [signedIncidence_minor_mem_sign and signedIncidence_isTotallyUnimodular](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/Probability/SpanningForest/IncidenceUnimodular.lean#L54-L112). The Lean matrix uses the opposite orientation over the reals.

A nonzero minor of the original incidence matrix is therefore a unit. A minor of an arbitrary product of matrices requires a separate argument. For instance A = [2], B = [1] have nonzero determinants but A has no left inverse over the integers localized at 2. Reduction modulo 2 already rules it out. See [Tomov, Theorem 6.2](https://hexagonmath.org/pdf/2612.06018v1#page=18) for the application to common forests.

## Two scales in the rate estimate

For a rational rate a/b with a ≥ b > 0, compare powers using integers. A block of length L and cost X passes when bᴸX ≤ aᴸ. At rate 3/2, blocks of lengths 2 and 3 can cost 2 and 3. Three copies of the first and two of the second cost 72 at length 12, and 2¹²·72 ≤ 3¹².

[Arithmetic.RationalProductPower.product](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalProductPower.agda) multiplies the inequalities. The exponents add. The theorem `blocks` handles repetitions, pads unused length using b ≤ a, and factors out a fixed cost per letter. [Tensor.RationalBlocking.power](../src/Tensor/RationalBlocking.agda) charges all pᵐ words in the expansion of an mth power over p letters.

The order of elimination matters. Fix an outer block length n. Suppose that for all large m

    ((br)ⁿ)ᵐ ≤ p(n)ᵐ c(n) ((as)ⁿ)ᵐ.

Then (br)ⁿ ≤ p(n)(as)ⁿ. Here c(n) can depend arbitrarily on n. If the bound holds for every sufficiently large n and p(n) ≤ (n+1)ᴰ with fixed D, the second comparison gives br ≤ as. For positive denominators this means r/s ≤ a/b. Both comparisons use [overhead-gap](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/OverheadElim.agda), which constructs a violating exponent for a strict reverse inequality.

This is the integer comparison in [Christandl, Hoeberechts, Nieuwboer, Vrana and Zuiddam, Theorem 2.2](https://arxiv.org/abs/2411.15789v2). Their proof uses a polynomial-size decomposition of each outer tensor power and convergence of regularized values. The finite inequalities here take the decomposition and rate bounds as inputs.

Run `scala-cli run examples/scala/FiniteBounds.scala` for independent numerical checks.

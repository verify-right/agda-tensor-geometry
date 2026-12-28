# How far can a flattening rank move?

Let a rational tensor have one leg of dimension b. Put that leg on the column side of a cut and call the rank r. Move it to the row side, keeping every other leg fixed, and call the rank s. Then

    s ≤ b r       and       r ≤ b s.

[TensorFlatteningSplit.rk-move-at](../src/Arithmetic/TensorFlatteningSplit.agda) proves both inequalities at any position. The multiplicative statement includes zero dimensions and zero ranks. At b = 1 it gives equality.

## One family of blocks

Fix the moved index at j. The remaining indices give a matrix Mⱼ. For b = 2 the flattenings, up to row and column permutations, are

    [ M₀  M₁ ]        and        [ M₀ ]
                                 [ M₁ ].

Factor the horizontal matrix through r coordinates. Restrict its right factor to the columns of each block. This gives each Mⱼ a factorization through the same r coordinates. To stack the blocks, allocate r coordinates to each j and let each output row select its own group. The resulting factorization has width b r. Transposing gives the other inequality.

[RationalRankBlocks.rank-row-blocks and rank-col-blocks](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalRankBlocks.agda) implement this argument with [factor](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalRankFactor.agda) and [rank-bound](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalRankBound.agda). The block restriction uses the same principle as [Mathlib's Matrix.rank_submatrix_le](https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/Rank.html#Matrix.rank_submatrix_le). The Agda proof constructs both factors directly.

## Sharpness and composition

Split a leg of dimension a·b into i and j. Keeping both on the original side preserves rank by rk-split. Moving j gives rk-split-separating. For positive a and b take T[i,j,k] equal to one when j = k and zero otherwise. When all legs lie on one side the rank is one. Separating j and k gives b independent rows or columns, even though i repeats the identity matrix. [sharp-increase and sharp-decrease](../examples/agda/Arithmetic/SeparatingSharpExample.agda) verify both directions for every positive a and b.

[TensorFlatteningSeparating.rk-cuts](../src/Arithmetic/TensorFlatteningSeparating.agda) compares arbitrary cuts by changing each differing leg once. The factor is the product of their dimensions. For legs of dimensions two and three this gives six. A particular tensor can have a smaller ratio. For instance, moving a leg and then moving it back leaves identical cuts, so the direct comparison has factor one.

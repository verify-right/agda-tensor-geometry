# agda-tensor-geometry

Constructive finite models of arithmetic tensor geometry in Agda. The library covers placed tensors, cut ranks, arithmetic realizations and comparison laws. See the [theorem index](docs/THEOREM-INDEX.md), [tutorial](docs/ATG-TEXTBOOK.md) and [checked revisions](docs/REPRODUCING.md).

## Research plan

1. Prove the two-leg integer-matrix adelic inequality. Apply finite AM–GM to the [Hadamard bound](docs/ATG-TEXTBOOK.md#prime-powers-and-minors), compare the selected sum of squares with the full Frobenius norm and prove the local logarithmic estimates.
2. Build finite two-error tests from shared labels and fixed-point retrieval. Start with Feng’s restricted-identity determinant bound and coordinate-rank examples, then isolate the arithmetic comparison required for the asymptotic width bound. [Feng, §§14–15 and Corollary 17.2](https://arxiv.org/abs/2612.21913v1).
3. Use a planar finite-place model to test one read or tag certificate. Eto’s account identifies the interfaces and the scope of the reported Lean verification. General adelic comparison remains a separate theorem. [Eto, §§5–6 and §10](https://hexagonmath.org/2612.01637v1).

Further work includes the signed arrangement complex, base change, multiplicity codes and descent.

## Dependency boundary

Finite tensor algebra, restriction, flattening rank and integer Smith certificates live in agda-linear-algebra. This library adds the group and arithmetic structure. See [Reproducing the build](docs/REPRODUCING.md) for dependency pins and verification scope.

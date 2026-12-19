# Requests to the agda-linear-algebra owner

Exact Agda types are added here when ATG needs an interface. None open.

Delegated earlier (signatures to be supplied by the owner when they exist):
`degree` (rank–nullity), `genk`, `Certificate` for `Arithmetic.ExactSequenceSandwich`, BKF Lemmas 4–7 with `inv-split`, extension classification.

ATG imports `Algebra.UniformizerValuation*` (commits 9fce4f3, d1a7e77) rather than recreating them.
`ATG-RESTORED-Valuation.agda.txt`: not written. The original `Algebra.Valuation` text is not recoverable from this session.

## Request: determinant of a Kronecker product (atg_16 P1.6) — DELIVERED 2026-12-19

`Matrix.KroneckerDeterminant.det-⊗` (agda-linear-algebra, branch `atg14-field-dimension`, commit `afde0fa`):

    det-⊗ : ∀ {m n} (A : Matrix m m) (B : Matrix n n) → det (A ⊗ B) ≈ det A ^ n * det B ^ m

over any `CommutativeRing`, with `_^_` from `Algebra.Properties.Semiring.Exp`. Supporting modules, also new:
`Matrix.DeterminantReindex` (det is invariant under an injective reindexing of rows and columns, and under casting
the size), `Matrix.DeterminantBlockDiagonal` (`det-bd`). Example: `Matrix.KroneckerDeterminantExample`.
The original request text follows.

## Request text (as filed)

Not present in agda-linear-algebra (`Matrix.Determinant` has `det`, `det-mul`; `Matrix.Kronecker` has `_⊗_`; no `det` of `⊗`).
Requested, over a `CommutativeRing R`, with `_^_` the natural-number power:

    det-⊗ : ∀ {m n} (A : Matrix m m) (B : Matrix n n) → det (A ⊗ B) ≈ det A ^ n * det B ^ m

Proof sketch: A ⊗ B = (A ⊗ I) · (I ⊗ B); det (A ⊗ I) = det A ^ n (block-diagonal after a permutation of rows and columns), det (I ⊗ B) = det B ^ m; then `det-mul`.
Needed for: degree of a tensor product of Breuil–Kisin-type matrices (ATG does not need it for the numerical tensor type, which uses `Arithmetic.TensorType`).

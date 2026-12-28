# Refactoring improvements

What the refactoring of December 2026 changed, how it was measured, and the commit of every result. Commit ids refer to
`agda-tensor-geometry` unless another repository is named.

To list the commits: `git log --oneline --grep '^Refactor'` finds the refactoring merges from 24 December 2026 onwards; the tables
give the earlier ones. `git show ID` shows a change, and `git show ID^:PATH` the file before it.

No theorem was weakened, and no axiom was added. The mathematics is established; the improvement is that each law is proved once.

## Repeated proofs replaced by shared ones

| Shared result | What it replaced | Commit | Lines |
|---|---|---|---|
| `Tensor.Reindex.Legs`, `at`, `restricts-along` (one function per leg; its matrices give a restriction), `Tensor.Legwise.pairIx`, `Matrix.Selection` (selecting rows or columns is multiplication by a 0/1 matrix), `LinearAlgebra.RankReindex` (renaming does not raise the rank) | five definitions of "one function per leg", eight of the paired index, and the hand-written selection matrices and rank lemmas in the clients. The modules `Arithmetic.IndexMaps`, `IndexSelection`, `SquareProductRestriction` are gone; their results are instances | linear-algebra and tensor-geometry: "one function per leg" | see the commits |
| `Algebra.WordSum` laws, now also for `box-add`, `box-nonneg`, `box-lead`, `PartitionSum.sumVec-*`, `Fourier.CharacterSum.sumVec-*`; `Algebra.WordProduct.sum-product`: a product of sums is a sum over words | one induction on the word length for each law; two proofs of the product law (`Probability.Finite`, `Fourier.CharacterSum`); statements kept | polynomial-algebra, probability, linear-algebra, math, tensor-geometry: "word sums" | see the commits |
| `Arithmetic.RestrictionPower.act-product` | a second proof of the same theorem, `KroneckerMaps.act-kron` | tensor-geometry: "one proof that the Kronecker product commutes with the action" | see the commit |
| `Tensor.RestrictionProduct.restricts-map₂`: an operation on two tensors that commutes with the action of matrices preserves restriction | separate proofs for the Kronecker product (`Arithmetic.KroneckerMaps.restricts-kron`) and the direct sum (`Tensor.DirectSumRestriction.restricts-direct`); names and statements kept | refactor-shapes, linear-algebra: "restriction of two-argument operations"; tensor-geometry: the commit that adds this row | clients shorter; new general modules |
| `Tensor.Bilinear`, `Tensor.MatrixMultiplication`, `Tensor.Strassen`: restriction is reduction of bilinear maps, rank is the number of products, and rank ⟨2ᵏ,2ᵏ,2ᵏ⟩ ≤ 7ᵏ | new connection. `Algebra.StrassenRecursive` proves the recursive program correct and `Algebra.StrassenCost` counts its operations; neither spoke of tensors | linear-algebra: "bilinear maps are tensors with three legs" | new modules |
| `Arithmetic.SignedRepresentation`: the Garnir relations and straightening for any representation with tabloid vectors, instead of only for `Fin n → V` | the function-space versions in fifteen modules; `straighten-functions` keeps the old theorem as an instance. New instance `Arithmetic.TabloidModule`, where `Arithmetic.StandardPolytabloidBasis` joins spanning and independence. Before, spanning was proved in a model where all polytabloids of shape (2,2) are 0, and independence in another model. Removed or renamed: `tab-vec`, `act-tab-vec` (now `vec`, `act-vec`), `actS-cong`, `actS-∘-≈ₑ`, `actS-conj`, `map-actS-↭` (now `act-cong`, `act-∘`, `act-conj`, `map-act-↭`) | tensor-geometry: the commit that adds this row | see the commit |
| `Tensor.CutGrowthPrefix`, `Tensor.EPRMaskGrowthGeneral`: same statements, faster check | `with` on the extraction theorem, replaced by `let`; `open PairFamily v Sp`, replaced by the three members used; two private copies of the ring, replaced by `Field` | tensor-geometry: the commit that adds this row | 128 s and 8.4 GB before, 7 s and 1.4 GB after; 313 s before, 9 s after |
| `Tensor.RestrictionCategory.restricts-map`: an operation that commutes with the action of matrices preserves restriction (map on the category of elements) | five separate proofs in `Tensor.LegPermutation`, `Tensor.LegSwap`, `Arithmetic.SquareSupplyPower`, `Arithmetic.UnitMapPrefix`; names and statements kept | refactor-shapes `b7ab986`; linear-algebra: "restrictions of tensors are the category of elements"; tensor-geometry: the commit that adds this row | see the commits |
| `Tensor.SpectrumComposition`: pullback and product of spectra; `Tensor.PowerMap.power-map` | direct proofs that the flattening rank product is a Spectrum, with a solver call in six variables; a separate pullback in `FreeWireGroupingAbstract`; two inductions on powers; names and statements kept | tensor-geometry: the commit that adds this row | see the commit; `Tensor.FlatteningRankProduct` checks in 11 s, before not finished after 600 s (3 GB) |
| `Matrix.BlockCat`: vertical and horizontal concatenation of matrices and their product laws, over a semiring | definitions and proofs in `Freyd.Cokernel`, `Freyd.Kernel`, `Matrix.ColumnConcat` and `Codes.HypergraphProduct`; names and statements kept | linear-algebra and math: "one vertical and one horizontal concatenation of matrices" | −63, +55 |
| `Algebra.FinSumBlocks`: a sum over Fin (m + n) by blocks and over Fin (m · n) by pairs, in any monoid | ten proofs of the first and six of the second; names and statements kept | polynomial-algebra `12fd648`; linear-algebra `231cf7e`; tensor-geometry: the commit that adds this row | clients −76, +37; new module +24 |
| `Matrix.BlockSum`: the direct sum of matrices of any shape over a semiring | four definitions with separate proofs of the product law (`bd`, `dsum`, `bdiag`, `Semilinear.Tensor._⊕_`); names and statements of the first three kept | linear-algebra: "one direct sum of matrices"; tensor-geometry: the commit that adds this row | clients −283, +42; new general modules +372 |
| `Algebra.FinSumSupport.sum-single`: a sum with one nonzero term, in any monoid | seven separate proofs in linear-algebra and tensor-geometry; names and statements kept | linear-algebra `d0a581a`; tensor-geometry: the commit that adds this row | see the commits |
| `Algebra.FibreFold`: folds over fibres in any commutative monoid, with the adjunction for idempotent ones | the direct proofs of locality and base change in `Probability.FibreSum` | polynomial-algebra `21265a4`, probability `5237f5f` | `FibreSum` 20 lines shorter; new general modules |
| `Algebra.FinMax`, `Algebra.FinQuantifier`: maximum, ∃ and ∀ over a finite set as folds, and the image of a map as ∃ along it | nine definitions of max, any and all with their proofs, and two of the image, in five libraries; public names and statements kept | polynomial-algebra `76bd014`, probability `5e39d71`, finite-fourier `b2f194e`, coding-theory `12d8562`, agda-math `68c3f9f`; tensor-geometry: the commit that adds this row | clients shorter; two new general modules |
| `Matrix.Base.delta-left`, `delta-right`, `Matrix.Identity`, `Probability.FibreSum.point`: a Kronecker delta selects one term of a sum (the unit law of the identity matrix) | fourteen inductions on `Fin` and five proofs that the identity matrix is symmetric, in four libraries; names and statements kept | probability `e2efdfa`, combinatorics `635c667`, linear-algebra `caa0f35`, agda-math `f7d2ed6`, tensor-geometry `75512fc` | clients +62 −159; shared lemmas +31 −4 |
| `Shape.Separate`: functions that are extensions in each variable, with uniqueness and closure under operations | separate inductions for multilinear functions of numbers, of matrix rows, and in `Arithmetic.PluckerExchange` | linear-algebra `8fe6dc5`, `a3a4b49` | `PluckerExchange` +3 −23; `Matrix.Determinant.Multilinear` 14 lines shorter; new general modules |
| `Matrix.Determinant.Multilinear`: det is the only alternating multilinear function with value 1 at I | separate proofs of det(AB), of the block-diagonal determinant and of Cauchy–Binet before grouping | linear-algebra `e6ff677` | +566 −418, with new general theorems |
| `Fin.Elimination`: dependent elimination of `Fin (m + n)` by blocks and `Fin (m * n)` by pairs | twelve case analyses, each with its own transport or recursion | polynomial-algebra `6bf9a06`, linear-algebra `75c0480`, `fc0e099` | +37 −51, and the shared module (+38) |
| `Algebra.Polynomial.Base` and `Taylor` as instances of the setoid versions | a second copy of the theory | polynomial-algebra `6c871ca` | +12 −644 |
| Laws of `Polynomial.ListRing` from one elimination rule | separate inductions | polynomial-algebra `a77bfbc` | +184 −278 |
| Evaluation and composition as instances of substitution | separate proofs | polynomial-algebra `6f502da` | +33 −73 |
| `X-shift` from `Polynomial.ListRing` | a second proof | linear-algebra `0b9f262` | +1 −16 |
| `Algebra.BoundedSum`: laws of finite sums from their computation rules | inductions in about 20 modules | polynomial-algebra `2a51180`, linear-algebra `a5875e3`, `9a5f6e7` | +288 −295 |
| `Arithmetic.IntegerDwork` as an instance of `Polynomial.Dwork` | a direct proof over ℤ (244 lines, now 97) | `d611438` | +49 −196 |
| `Arithmetic.PointGroup`: points of the plane as an abelian group | 25 private proofs in 17 modules | `a5ccf0b`, `e229605` | +82 −101 |
| `Algebra.FormalSums`: formal sums over a monoid | products of lists in five modules | `13b91f2` | +219 −100 |
| `Algebra.FoldMap`, `FoldMapVec`, `LeftIdentityMonoid`: laws of functions with the rules of `foldMap` | 11 laws in 7 modules | `bd9f591`, `2f40657`, `19135c4` | +277 −29 |
| `Arithmetic.WalkChange`, `Relation.FirstAlongFold`: first change along a walk or fold | special-case proofs | `45ce368`, `fe1f74f` | +190 −92 |
| `Algebra.Ultrametric`: balls for values in any ordered type | the special case | `1e6626c` | +56 −37 |
| `Algebra.AffineMonoid`: Horner's rule as a fold | new connection | `167f845` | +71 −0 |
| `Lattice.Generated`: meets and joins of lists as folds | separate proofs | `83ef8ab` | +31 −9 |
| `Reduction.LengthBound`: coefficients beyond the length vanish | five copies | `ce184a5` | +24 −26 |
| Subset size and `scanl` of the standard library | four counts of `true`, one partial sum | `6a44918`, `4fd7778` | +14 −22 |
| `Relation.ClosureOperator`: closures as monads relative to membership | new connection, four instances | `99156f5` | +68 −0 |
| `CutGeometryAuto.upper-piece-from`, `lower-piece-from`: both pieces of a cut hull from one minimum method | the same construction in `CutGeometryAuto` and `CutGeometryClipHull` | `3f89dc5` | +18 −13 |
| **Total** | | 23 commits | **+1599 −1918** |
| `Algebra.InterleavedSums.∈-scanl⁻`: partial sums of interleaved lists, for any commutative semigroup | a proof over ℚ × ℚ with its own interleavings in `Arithmetic.PolygonHull` (33.7 s to check, now 12.0 s) | `4969751` | +71 −52 |
| `LinearAlgebra.Factorization.factor-kernel`: a factored matrix kills the kernel of its factor | a second proof of `ker-R⇒A` in `Presentation.RowComplement` | `468946e` | +3 −1 |
| `LinearAlgebra.DotAlgebra.dot-neg`: the dot product commutes with negation | five copies in `Presentation` and `Algebra.SubspaceVanishing` | `bb53387` | +13 −51 |
| `Arithmetic.EdgeCutCrossingsOrdered.crossings-ordered` | a second construction of the same statement in `Arithmetic.EdgeCutCrossings` | `3cb35b6` | +9 −72 |
| `Algebra.FoldMap` and the standard library's `filter` | the laws of list sums and a filter with its lemmas in `Arithmetic.LabelEnumeration` | `02d43bb` | +28 −88 |
| `Matrix.IdentityBlocks.I-same`, `I-off`: the entries of the identity matrix over any semiring | 13 copies in `Algebra` and `Arithmetic` | `91bf14f` | +37 −142 |
| The same lemmas, exported names kept | 6 more copies: `SquareStar`, `SelectionScatter`, `GroupedWordProjection`, `RationalRankFactor`, `GradedMap`, `SmithTorsionPivots` | `83cea95` | +17 −38 |
| `Matrix.Ring.sum-neg`: negation is a homomorphism of (R, +), so it commutes with finite sums | four copies; in `Algebra.HeightTower` also its own `sum` with three laws | `8a9230b` | +11 −43 |
| `Polynomial.BoundedSum.sumN`: laws of Σ over i < n as instances of `Algebra.BoundedSum` | `sumTo` with four inductions in `Arithmetic.FiniteDifference` | `d5e6393` | +26 −42 |
| Existing sums and their laws in five modules | private sums with their own inductions | `8594446` | +27 −51 |
| Standard library `sum` in `Algebra.Polynomial.TabulateTaylor` | a private sum and five inductions | polynomial-algebra `6a797df` | +13 −18 |
| `Fin.InjectiveSum.Σ` is the standard library's sum; constant sums | 25 inductions; one new | linear-algebra `050603a`, `9945685`; merge `c62d110` | +55 −113 |
| `Algebra.RationalAMGM.qsum`, `qprod` are the standard library's sums | five inductions | `b6ecb12` | +12 −21 |
| `Algebra.WordSum`: sums over words, laws from two computation rules; subsets, selectors, fermionic states and the determinant are instances | about 35 inductions; one new | polynomial-algebra `ba15c68`, linear-algebra `3b3ca3d`, merge `b7983f0` | +262 −157 |
| The standard library `sum` in `CubeInfluence`, `SliceRank`, `DividedDifference`, `ExponentVectors` and `DeletionComplex` | five private sums over `Fin n` and 9 inductions | `d066ba7`, `78e6df4` | +49 −100 |
| `Algebra.FinSum`: monotone, closed and homomorphism laws of sums, from the parametricity of `foldr` | 22 lemmas in 20 modules | polynomial-algebra `f2b0de3`, `6a3dfd1` | +84 −53 |
| `Algebra.FinSumSupport`: sums whose terms vanish, everywhere or away from one index; polynomial sums are the standard `sum` | copies of the two lemmas in seven modules, two private polynomial sums and their laws | polynomial-algebra `aabe436`, `370cbef` | +60 −108 |
| `Polynomial.Multivariate.Fusion.fusion`: a ring homomorphism after an evaluation is an evaluation | five separate proofs in `Multivariate`, `WittTransport`, `WittFrobenius` | polynomial-algebra `29a475b` | +44 −35 |
| Laws of `Algebra.BoundedSum`, `*-distribˡ-sum` and one homomorphism lemma | inductions about finite sums in 12 modules | `2cfb279`, `46a4cf8`, `8c5fdb0`, `ed09954`, `d33e0d9`, `7ffe6f3`, `96ef754`; linear-algebra `872227c` | +110 −131 |
| `Arithmetic.OrderedDomainSum`: bounded sums in an ordered domain, from `Algebra.BoundedSum` | two copies of the sum and its laws in `PrimeVecWeightEv` and `PrimeWeightRank` | `7f1e139` | +49 −64 |
| `QEC.ChainIsoDistance`: equations on F₂⁴ decided by exhaustion | tables of 16 cases | `a6b036b` | +23 −96 |
| `Arithmetic.PlanarModelNE` as the only planar model | `PlanarModel`, which has no instance, and the vacuous theorems over it | `41e2287` | +42 −385 |
| `Coding.Vector.Certificate.certify`: soundness with the distance bound and the correction property as parameters | three copies of one proof | qec `9462395` | +33 −41 |
| Matrix column operations are row operations on the transpose | column versions proved separately | linear-algebra `785bf82` | +43 −110 |
| Chain spread, projection chain and sign split over ℚ are instances of the ordered-domain versions | the proofs over ℚ | `346039e`, `39881e1` | +137 −839 |
| The splice theorem takes the side as a Boolean; walks and rotations use the group of points | mirrored proofs | `b352ec3`, `84d67fc`, `a013b53`, `fead2ab` | +187 −347 |
| Lemma A.10: ordered edge-cut lists and the collinear case, stated once; a weaker geometric hypothesis | repeated definitions and proofs | `1c5514e`, `53aaa2c` | +80 −205 |
| Prime valuations, Bernoulli's inequality, truncated subtraction and five standard-library lemmas | second copies | `85b2e4f`, `02a3a68`, `02e5f49`, `8e8141d` | +50 −236 |
| `Matrix.Concat`: `vcat` and `hcat` over any set of entries, with block, elimination, interchange and transposition laws | seven definitions of stacked or adjoined matrices, two copies of the dot product of joined rows | linear-algebra `858b739`, `5f2ee24`; `02654f3` | +168 −180, linear-algebra +342 −338 |
| `Algebra.CoordinateSystem` (agda-linear-algebra): coordinate systems on any type with a sum, a zero and an action of a field | two copies of the invariance of dimension, `Algebra.CoordinateDimension` for truncated series and `Algebra.KCoordinateDimension` for vectors over K | linear-algebra `9bad4f7`; tensor-geometry: the commit that adds this row | −190, +127 |
| `Arithmetic.WeightedSum`: sums Σ c · f u over weighted directions respect zero, sums, scalar multiples and order | an induction for each law in `DirectionalWidth`, `DirectionalWidthK`, `ZonogonWidth` and `ZonogonWidthDir` | tensor-geometry: the commit that adds this row | −223, +151 |
| `Arithmetic.A10AllFinal.a10-all‴`; `Arithmetic.CutExtractionSharp.cor-3-3-sharp` | a second proof of Lemma A.10 in `A10AllFinal2`, now an instance; a second proof of Corollary 3.3 in `CutExtractionCorollary`, now a consequence of the sharper bound | tensor-geometry: the commit that adds this row | −207, +63 |

The commits up to 24 December made the libraries 657 lines smaller. Of these lines, 632 come from `6c871ca`, which removed a second copy of a theory.
The gain elsewhere is reuse, not length.

Reuse differs. `PointGroup` has 17 clients and the `foldMap` laws 12, while `FoldMapVec`, `AffineMonoid` and `FirstAlongFold`
have one each.

## Refactors of 27 and 28 December in numbers

Lines of Agda source in all repositories, without documentation. Declarations: added minus removed type signatures, counted
by pattern, so approximate.

| Refactor | Lines | Declarations | Checking time | New theorems or uses |
|---|---|---|---|---|
| Change of index as a span; products of sums (`5ca0951` and four library commits) | +765 −981 (−216) | −42 | unchanged: 8 s and 8 s for the three modules with comparable runs | one law for restriction, determinant and rank under a change of index; a product of sums is a sum over words, in any commutative semiring |
| `Matrix.Concat` (`02654f3`, linear-algebra `858b739`, `5f2ee24`, qec `9a6e9b1`) | +526 −523 (+3) | −22 | unchanged: 17 s and 18 s for the three modules with comparable runs | interchange and transposition laws; the block transpose follows from them |
| One proof of x^q = x in a finite field (math `463c80b`) | +2 −154 (−152) | −18 | not measured | none; a copy removed |
| `let` instead of `with`, fewer copied members (`8fed52c`) | +23 −23 (0) | −2 | `CutGrowthPrefix` 128 s → 7 s, 8.4 GB → 1.4 GB; `EPRMaskGrowthGeneral` 313 s → 9 s | none; statements unchanged |
| Five slow modules, commits "Faster checking" of 28 December | +170 −106 (+64) | +7 | see the next table: 1,316 s → 35 s in total, largest 11.2 GB → 1.4 GB | three growth-cut theorems for the flattening-rank product, which could not be checked before |
| Two sums of naturals in linear-algebra (`bd102d0`) | +8 −15 (−7) | −2 | not measured | none; standard library lemmas |
| One proof of the Garnir vanishing theorem (`Arithmetic.GarnirAssemblySetoid.garnir-vanishing-lists`) | +54 −91 (−37) | −6 | unchanged: 6 s for `GarnirAssemblySetoid` and `PolytabloidVector` | the theorem for lists of signed endomorphisms, without tableau data; the versions for equal and for pointwise equal permutations are instances |
| Coordinate systems over any space of vectors (linear-algebra `9bad4f7`) | +127 −190 (−63) | −22 | unchanged: `KCoordinateDimension` 2.8 s before, 4.4 s after; `JetCokernel` 9.7 s, 8.7 s | `dimension-mono`: a coarser relation has no larger dimension; `dimension-unique` follows from it |
| Laws of weighted sums over directions (`Arithmetic.WeightedSum`) | +151 −223 (−72) | −20 | 3 s to 7 s before; 6 s to 9 s after, with several checks running at once | one linearity and one monotonicity law for all four directional widths; a new width needs only its own function of the direction |
| Lemma A.10 and Corollary 3.3 each proved once (`A10AllFinal2`, `CutExtractionCorollary`) | +63 −207 (−144) | −18 | `A10AllFinal2` 58 s, 4.7 GB → 10 s, 1.7 GB; `A10AllFinal` 33 s → about 41 s, because it now holds `flat-cmp-wrap`, and needs a 6 GB heap; `CutExtractionCorollary` 7 s → 8 s | the exponent k·k follows from the sharper bound; `flat-cmp` of `A10AllFinal` is derived from the price law e{p, q} ≤ 0 |

## Checking time

One module with its imports already checked, Agda 2.10.0 (`281cb2a545`). Single runs, so differences of a second or two mean
nothing.

| Module | Before | After | Commit |
|---|---|---|---|
| `Arithmetic.ClipChain` | 582 s, 6.1 GB | 5 s, 1.3 GB | `7a8dec0` |
| `Arithmetic.ClipPolygonCut` | 124 s, 5.6 GB | 4 s, 1.0 GB | `7a8dec0` |
| `Arithmetic.ClipSideHulls` | 47 s, 3.6 GB | 5 s, 1.2 GB | `7a8dec0` |
| `Arithmetic.EdgeCutCut` | 340 s to 545 s | 15 s, 1.5 GB | `25325cb` |
| `Arithmetic.ClipPolygonClipped` | 237 s, 6.3 GB | 12 s, 1.2 GB | `3e1b216` |
| `Arithmetic.OpenFactsRad` | 221 s, 3.1 GB | 10 s, 1.8 GB | `cbed1d5` |
| `Arithmetic.A10Final` | 220 s, 2.9 GB | 8 s, 1.4 GB | `8ac1d09` |
| `Arithmetic.EdgeCutNodeHyp` | 85 s, 4.9 GB | 11 s, 1.6 GB | `e56def9` |
| `Arithmetic.ClipPerimeterFinite` | 239 s and 311 s | 4 s | `b77dc34` |
| `Arithmetic.A10EdgeTotal` | not finished after 300 s | 5 s | `658e733` |
| `Algebra.SmithDeterminantLength` | 142 s, over 4 GB | 8 s, 0.7 GB | `024870e` |
| `Arithmetic.A10Limit` | 170 s | 8 s, 1.2 GB | `f33974c` |
| `Algebra.SpecializationProfile.ObservationExample` | 145 s, 2.4 GB | 5 s, 1.2 GB | `142638b` |
| `Algebra.JetRankSmithExample` | 82 s, 2.0 GB | 5 s, 1.2 GB | `142638b` |
| `Algebra.SpecializationProfile.PresentedExample` | 58 s, 2.1 GB | 5 s, 1.3 GB | `142638b` |
| `HN.Variational` | 61 s, 8.1 GB | 5 s, 0.8 GB | `76fb133` |
| `Arithmetic.FinPrimeField` | 34 s | 5 s, 0.6 GB | `0d5d415` |
| `Arithmetic.SmithValuation` | 20 s, 4.0 GB | 4 s, 1.0 GB | `a097879` |
| `Arithmetic.DegreePrice` | 12 s, 2.8 GB | 4 s, 0.7 GB | `9e452b5` |
| `Finite.AbelZero` | 10 s, 2.5 GB | 3 s, 0.7 GB | `48dc7e2` |
| `Arithmetic.TabloidDominanceSmall5` | 507 s, 8.6 GB | 4 s, 0.8 GB | 28 December |
| `Tensor.FlatteningRankProductEPR`, with the cut theorems | 501 s, 2.3 GB | 9 s, 1.4 GB | 28 December |
| `Arithmetic.TriangleExitExample` | 159 s, 1.1 GB | 5 s, 1.0 GB | 28 December |
| `Arithmetic.GarnirConjFixes` | 95 s, 11.2 GB | 9 s, 1.2 GB | 28 December |
| `Arithmetic.GarnirStep` | 54 s, 3.1 GB | 8 s, 1.2 GB | 28 December |

These modules did not check within 6 GB or 600 s before:

| Module | After | Commit |
|---|---|---|
| `Arithmetic.HullBetween` | 6 s, 0.9 GB | `ddea2de` |
| `Arithmetic.HullPolygon` | 4 s, 1.0 GB | `84d6824` |
| `Arithmetic.WidthMask` | 5 s, 1.2 GB | `84d6824` |
| `Arithmetic.ClipPolygonExample` | 11 s, 0.9 GB | `7c47bad` |
| `Arithmetic.ClipPerimeterExample` | 7 s, 0.9 GB | `1e79449` |
| `Arithmetic.A10FiniteExample` | 5 s, 1.3 GB | `65028ed` |

The speedups come from how a proof is written, not from the shared laws above:

1. Prove a result for a general structure, then apply it to the concrete field in one short step.
2. Take proofs apart with `let`, or with a helper that has an explicit type, instead of `with`.
3. Give implicit arguments whose inference would evaluate a concrete computation.
4. Name an instantiated module once instead of repeating its parameters in types.

## Tools for checking and proving

| Tool | Result | Commit |
|---|---|---|
| `scripts/agda-check.sh`: larger allocation area | less garbage collection while interfaces load | `dbdc7a0` |
| `scripts/agda-check.sh`: memory claims from past use, `--warm` | effect being measured | `dd13363` |
| `scripts/agda-check.sh`: stop a module after 60 s | effect being measured | `271ce5c`, `25c8a18` |
| `tools/agda-server`: many checks with one loaded Agda (experiment) | six modules at once: 28 s, 2.4 GB; separately 29 s, 7.7 GB; 10 of 10 answers as the normal Agda | aegle `50b41e7` |
| `tools/agda-session`: search for short proofs at a hole | 32 of 60 unseen lemmas; Agda's own search 24 | aegle `348f6d1`, `d8bd8eb`, `7756370` |
| `tools/aegle-local shapes MODULE`: name the law that each lemma states | 0.3 s for a module; 38 of 41 checked answers right; about 10 of 18 laws found in an unseen sample | aegle `2407e45` |

The server needs another 7 s to load, once. The aegle commits are on its local branch `import-and-outline`.

## Verification

For each change, the changed modules and their direct clients passed Agda with `--safe` and `--without-K`. For
`Algebra.FormalSums` and `Relation.ClosureOperator` this was repeated on the merged code (23 modules). The whole library has not
been checked since the last merges.

## Remaining work

1. `ChainSpread`, `SignSplit` and `ProjectionChain` over ℚ as instances of the versions over an ordered domain (`c684142`).
2. Subset sums in three modules, two searches for a least number, and the assumption `ℓ 𝟎 ≡ 0ℚ` in `ConvexClipTransport.Linear`,
   which follows from its other laws on paper but not yet in Agda.
3. Functors, adjunctions, traversals and optics as shared structures.
4. Shared theories of Smith forms, valuations and quadratic orders, not yet investigated.
5. Slow definitions, in one build of `Arithmetic.OpenFactsRad` with its imports: `RadicalLift.tower-hom` 98 s, `CutCrossingsOrdered.sitesZc`
   62 s, `SegmentEndpoints.comp` 48 s, `ClipWidthPolygons.clip-width-polygons` 47 s, `ClipWidthCut.widths-clip` 46 s,
   `ClipPolygon.polygon-clip-perimeter` 42 s, `ClipPerimeter.assemble` 32 s.

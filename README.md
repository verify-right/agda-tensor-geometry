# Arithmetic tensor geometry

Constructive Agda proofs about finite tensors, filtrations and integer lattices.

Tensor restriction asks which tensors can be obtained by a linear map at each leg.
Placing the legs in the plane assigns a cost to sharing a label. At two sites
the cost of a nonzero rational tensor is distance times log matrix rank
([Eto, Theorem 3.12](docs/TENSOR-ROADMAP.md#placed-tensors)).
This is where tensor geometry meets the library’s work on integer matrices.

Filtrations, Harder–Narasimhan theory and arithmetic descent form a parallel
development. The [tensor roadmap](docs/TENSOR-ROADMAP.md) separates shared
finite proofs from spectral existence and arithmetic comparison.

All proofs are constructive and checked with `--safe --without-K`, with no postulates or holes.

- [Tutorial](docs/ATG-TEXTBOOK.md): definitions, motivation and examples, in order of dependency.
- [Theorem index](docs/THEOREM-INDEX.md): indexed results and assumptions, with links to the source.

## How the mathematics fits together

Solid arrows are dependencies. Dashed arrows are connections that are planned or only partly formalised.

```mermaid
flowchart TD
    F["Constructive mathematics"]

    F --> A["Algebra and linear algebra"]
    F --> C["Category theory"]
    F --> D["Finite combinatorics and probability"]

    A --> T["Multilinear algebra"]
    A --> V["Valuations and Smith theory"]
    A --> H["Homological algebra"]
    A --> W["Symmetric functions and Witt rings"]

    C --> E["Enriched monoidal categories"]
    D --> N["Matroids, networks and optimization"]
    D --> I["Information theory and Fourier analysis"]

    T --> R["Restriction, degeneration and contraction"]
    T --> K["Rank and decomposition theory"]
    V --> L["Filtered modules and HN geometry"]
    V --> P["Specialization profiles and finite jets"]
    H --> O["Margins, homology and torsion"]
    W --> S["Ghost coordinates and spectral arithmetic"]

    N --> K
    N --> O

    R --> G["Asymptotic spectrum of tensors"]
    K --> G
    I --> G

    G --> EU["Euclidean spectral geometry"]
    G --> MO["Modular spectral geometry"]

    E --> X["Constructive enriched tensor transformations"]
    R --> X
    K --> X
    P --> X
    O -.-> X
    S -.-> X

    EU --> ATG["Arithmetic tensor geometry"]
    MO --> ATG
    L --> ATG
    P --> ATG

    ATG --> AD["Simultaneous adelic comparison"]
    S -.-> AD
    O -.-> ATG
    X -.-> ATG

    X --> SW["Verified tensor algorithms and compilers"]
    N --> SW
```

## Roadmap

* [x] Finite mathematical foundations
  - [x] [Linear algebra and rank](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankSubspace.agda)
  - [x] [Tensor products](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Tensor/Product.agda)
  - [x] [Subspace lattices](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/Subspace.agda)
  - [x] [Relations](https://github.com/verify-right/agda-module-theory/blob/develop/src/Relation/Difunctional.agda) and [duality](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/SignedDuality.agda)
  - [x] [Homology and Künneth formulas over fields](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/FieldKunneth.agda)
  - [x] [Finite distributive lattices and adapted bases](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/AdaptedBasis.agda)
  - [x] [Recursive graded cancellation](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/GradedRecursiveCancellation.agda) and [finite perturbation lemma](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/Perturbation.agda)
  - [x] [Arrangement homology](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/ValueHomology.agda) and [graded Künneth formula](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/GradedKunnethDegrees.agda) over finite fields
  - [x] [Mapping cone exactness](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/ConeTransfer.agda)
* [ ] Filtration geometry
  - [x] [Valued lattices](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/Valued.agda)
  - [x] [Joint grades](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/JointGrade.agda)
  - [x] [Harder–Narasimhan filtrations](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/Series.agda)
  - [x] [Computable HN filtrations](src/HN/FiniteProducer.agda)
  - [x] [Dominance and uniqueness](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/Uniqueness.agda)
  - [x] [Canonical strict HN chains](src/HN/FlagChain.agda) and [reduced grade profiles](src/HN/FlagProfile.agda)
  - [x] [Threshold maximizers](src/HN/Threshold.agda)
  - [x] [Jordan–Hölder length invariance](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/JordanHolderPayoff.agda) for semistable integer payoffs
  - [x] [HN games: first-mover algorithm](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/Game.agda), [duality](src/HN/GameDuality.agda) and [semistability](src/HN/GameRestrict.agda)
  - [x] [Stability](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/StabilityFlags.agda) and [perturbation bounds](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/PerturbationBound.agda)
  - [x] [Nested-lattice perturbations](src/HN/NestedPerturbation.agda) under supermodularity, with [sufficient conditions and counterexample](src/HN/NestedSupermodular.agda)
  - [x] [Rearrangement bounds](src/Lattice/RearrangementDistance.agda) for joint-grade tables and [Bruhat order of complete flags](src/Lattice/TableBruhat.agda)
  - [x] [Euclidean geometry on a common apartment](src/Filtration/Apartment.agda)
  - [ ] [Tensor-product filtration pairing](src/Lattice/TensorApartment.agda) — proved for split filtrations with additive grades
  - [ ] General filtration metric geometry beyond common apartments
  - [x] [Variational minimum and quadratic objective gap](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/Variational.agda)
  - [x] [Semistability on constant-grade intervals of minimizers](src/HN/SemistableInterval.agda), starting on the HN polygon
  - [x] [Full variational characterization: rank recovery and normal form of the flag profile](src/HN/VariationalCharacterization.agda)
* [ ] Arithmetic geometry
  - [x] [Smith normal form](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Algebra/EuclideanSmith.agda)
  - [x] [Hermite normal form](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Integer/Hermite.agda)
  - [x] [Valuations](https://github.com/verify-right/agda-number-theory/blob/develop/src/NumberTheory/Valuation.agda)
  - [x] [Graded determinant bounds](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/DeterminantGrading.agda)
  - [x] [Majorization](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/Majorization.agda)
  - [x] [Legendre criterion](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/Legendre.agda), [decidable majorization](src/Arithmetic/MajorizationDecide.agda) and [Karamata equality](src/Arithmetic/KaramataEquality.agda)
  - [x] [Convex piecewise-linear functionals](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/ConvexFunctional.agda)
  - [x] [Sorted tensor types](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/TensorType.agda) — numerical profiles
  - [x] [Divisibility matching and diagonal tensor restriction](src/Arithmetic/DiagonalTensor.agda)
  - [x] [Smith determinant divisibility under products](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithProduct.agda) and [valuation bounds for powers](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithPowerValuation.agda)
  - [x] [Invariant-factor and p-adic profiles](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithPAdic.agda)
  - [x] [Symmetric-power determinant formula for 2×2 matrices over commutative rings](src/Arithmetic/SymmetricPowerDeterminantGeneral.agda)
  - [x] [Finite-prime adelic comparison at integer scale](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/AdelicComparison.agda)
  - [x] [Uniqueness of invariant factors](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Algebra/SmithDivisors.agda)
  - [x] [Saturation](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/Saturation.agda) and [arithmetic defects](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SaturationDefect.agda)
  - [x] [Saturation index](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SaturationIndex.agda) and [kernel correction](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/MatrixCorrection.agda)
  - [x] [Cyclic Tor orders](src/Arithmetic/CyclicTor.agda) and [prime-power layer lengths](src/Arithmetic/TorLayer.agda)
  - [ ] [Integral Künneth formula](src/Arithmetic/KunnethLayer.agda) — numerical layer formula only
  - [ ] [Exact sequences](src/Arithmetic/ExactSequenceSandwich.agda) — numerical bounds from exactness certificates; general module-theoretic construction open
  - [ ] [Relative-position inequalities](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RelativePositionTriangle.agda) — type-level triangle from certificates; general DVR bridge open
* [ ] Arithmetic descent
  - [x] [Frobenius endomorphism](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Algebra/Frobenius.agda)
  - [x] [Semilinear maps](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Semilinear/Map.agda)
  - [x] [Artin–Schreier exactness](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ArtinSchreier.agda)
  - [x] [Truncated Witt vectors](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Polynomial/WittDwork.agda)
  - [x] Length-2 Witt vectors of every commutative ring at every prime: [carry polynomial](src/Arithmetic/WittCarryPolynomial.agda), [`W₂-CommutativeRing`](src/Arithmetic/WittLength2UniversalBundle.agda).
  - [ ] [Semilinear descent](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescentCocycle.agda) — partial
  - [x] [Frobenius-stable subspace core](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusCore.agda) and [trace-dual reconstruction under exact order](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescentExact.agda)
  - [x] [Weak admissibility and slope-zero semistability](src/HN/WeakAdmissibility.agda) in the finite lattice model
  - [x] [Tate twists of lattice degrees](src/HN/TateTwist.agda)
  - [x] [Truncated lattice pairs](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/TruncatedLatticePair.agda) with common adapted basis
  - [x] [Truncated-series Smith length example](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/LatticePairSeriesBridge.agda)
  - [x] [Affine fixed points and orbit drift on permutation cycles](src/Arithmetic/AffineOrbit.agda)
  - [x] [Shtuka defect composition with kernel correction](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/ShtukaExact.agda) for standard integer lattices
  - [x] Multiplicative Hilbert 90 ([`Hilbert90Full.hilbert90`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/Galois/Hilbert90Full.agda), [`CharacterIndependence`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/Galois/CharacterIndependence.agda))
  - [ ] General arithmetic shtukas
* [ ] Quantitative resource calculus
  - [x] [Quantitative adjunctions](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/AdjunctionDefect.agda)
  - [x] [Rank-budget transport](src/HN/BudgetedMap.agda) and [meet/join adjunction defects](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/MeetJoinAdjunction.agda)
  - [x] [Abstract defect composition and cocycle](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/DefectCalculus.agda), with [nullity instance](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/NullityDefect.agda)
  - [x] [Subadditive defects have a canonical exact correction](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/DefectSubadditive.agda), with [residue and truncated saturation instances](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/DefectSubadditiveSaturation.agda)
  - [x] [Smith kernel length is subadditive under matrix product](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithKernelDefect.agda) and [prime defect has an exact inclusion–exclusion law for diagonal matrices](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/PrimeDefectComposition.agda)
  - [ ] Unified adjunction, saturation and matrix defect interface
  - [x] [Integer height bounds](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/HeightCalculus.agda)
  - [x] [Resource composition](src/Algebra/ResourceComposition.agda)
  - [x] [Compositional resource certificates](src/Algebra/CertifiedChain.agda)
  - [x] [Composition of invariant-preserving stages](src/Algebra/CertifiedStage.agda) with attached resource profiles
  - [x] [Recursive cost certificates](src/Algebra/RecursiveCost.agda)
  - [x] [Strassen base-step correctness](src/Algebra/StrassenCorrect.agda), [operation counts and growth bounds](src/Algebra/StrassenCost.agda) Recursion: [`StrassenRecursive.S-correct`](src/Algebra/StrassenRecursive.agda), count [`StrassenRecursiveCost`](src/Algebra/StrassenRecursiveCost.agda).
  - [ ] End-to-end recursive implementation with machine-checked resource accounting
  - [ ] Certified bit complexity
  - [ ] General algorithmic complexity

### Constructive tensor transformations

* [x] [Count power-restriction slots by a binomial coefficient](src/Arithmetic/SlotCount.agda) (`slots m t ≡ choose (t + m) m`) and [use that count as the copy budget](src/Arithmetic/BinomialPower.agda). [SquareBinomialPower](src/Arithmetic/SquareBinomialPower.agda) applies it to the five-leg leading relation: `choose (k·6n² + 4, 4)` copies. At `n = k = 1` that is 210. [SquareSourceBinomial](src/Arithmetic/SquareSourceBinomial.agda) composes the same count with the source lift. [SquarePowerRestriction](src/Arithmetic/SquarePowerRestriction.agda) and [SquareSupplyPower](src/Arithmetic/SquareSupplyPower.agda) still use the padded count `(1 + k·6n²)⁴`, which is 2401 at the same point.
* [x] Remove unused degree slots from a supplied vanishing proof. [One surviving slot](src/Arithmetic/SingleSlotRestriction.agda), [a zero matrix in the first leg or the next](src/Arithmetic/VanishingLeg.agda), [an injected set of slots, including none](src/Arithmetic/ActiveSlotRestriction.agda), [profiles outside a supplied support](src/Arithmetic/DegreeProfilePruning.agda), [one profile forced by lower degrees](src/Arithmetic/UniqueDegreeAction.agda), and [a leg supported only in degree zero](src/Arithmetic/ConstantLegExtraction.agda). A shared coefficient is not a unique profile. The polynomial bound used for price estimates is unchanged.
* [ ] Test finite label aggregation on the square contraction. A fibre sum needs a bound on the whole fibre. Entrywise bounds alone can incur a multiplicity factor.

The [work queue](docs/SQUARE-ACTION-QUEUE.md#next-proofs) separates the square price comparison, coefficient extraction, finite geometry and two-site arithmetic. Each batch lists prerequisites and open mathematical questions. Square-action batches S1–S6, T1–T4, B1–B5, D1–D7, G1–G6 and R1–R7 are on local `develop`, together with A1–A3, the dimension-1 splice H1 and the degree-profile encoding H3. P2–P4 and G8 wait on `relabel-price` and `merge-price`. G7 waits on the projected-cut statement H4. R8 waits on the rank-ratio normalization H6. The five-site comparison, the wire law, logarithmic normalization and the price theorems remain open. Declarations and hypotheses are in the [theorem index](docs/THEOREM-INDEX.md).

### Two proof routes to planar tensor geometry

The [spectral geometry route](docs/TENSOR-ROADMAP.md#euclidean-geometry) aims to
construct compatible prices and prove that Euclidean flats exist. The
[direct planar route](docs/TENSOR-ROADMAP.md#which-proofs-can-be-shortened)
starts with a price on rational tensors and asks which axioms force its values.
Both routes aim at the two results below. Checked items are finite proofs on
local `develop`. The full price theorems remain open in Agda. Sources for the
open obligations are in the [theorem index](docs/THEOREM-INDEX.md).

[General spectral geometry](#general-spectral-geometry) · [Direct planar proofs](#direct-planar-proofs) · [Arithmetic comparison](#arithmetic-comparison)

| Result | Spectral geometry | Direct planar proof |
|---|---|---|
| A shared label of size q costs half the hull perimeter times log q | OpenAI, Theorem 5.3. Use spectral additivity, projection averages and approximation by triangle support functions. | Eto, Theorem 3.4. Copy labels by interpolation and cut the hull along supporting lines. The preflat axioms suffice, even without the sum law. |
| Joint convexity as the legs move | OpenAI, Proposition 3.3. Control index motion along geodesics using exterior powers. | Eto, Theorem A.11. For a given flat, split one moving leg into two adjacent exterior degrees and apply the sum law. |

Both convexity proofs use fermionic identities. The [shifted crossing
estimate](docs/TENSOR-ROADMAP.md#euclidean-geometry) serves the stronger
CAT(0) curvature theorem. Neither convexity proof requires that theorem.

### General spectral geometry

* [ ] [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
  - [ ] Flattening rank as a spectral point (§2)
    - [x] [Local restriction witnesses](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Restriction.agda) and [transport of cut factorizations](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/CutRank.agda) by `factor-mono`
    - [ ] For a fixed nontrivial cut over a finite field, prove that a factorization through r coordinates exists exactly when the flattened matrix has rank at most r. Extend the indexing used in [CrossingRank](src/Arithmetic/CrossingRank.agda) to arbitrary shapes.
    - [ ] Relate [partywise products and direct sums](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Legwise.agda) to Kronecker products and block diagonals. Reindex product coordinates and remove the zero rows and columns from mixed summand choices. Apply `Tensor.CutSpectrum.rank-diag` and `KroneckerRank.kronecker-rank`.
    - [ ] Prove strict comparison over **all** spectral points and transfer of joint spectral values across field extensions (Lemmas 2.2–2.3). A fixed cut gives necessary tests for restriction.
  - [ ] Integral crossing decompositions (§§3–4)
    - [x] [Two transverse cuts and their ordinary sum](src/Arithmetic/Crossing.agda) with [finite-field rank bounds](src/Arithmetic/CrossingRank.agda) on the respective cuts
    - [x] [Exterior bases](src/Arithmetic/FermionBasis.agda), [creation and annihilation identities](src/Arithmetic/FermionOperators.agda) and [factorization through adjacent grades](src/Arithmetic/FermionCrossing.agda) (3.2)
    - [x] [Assembly of channels indexed by blocks and multiplier terms](src/Arithmetic/FermionChannels.agda)
    - [x] Expand normal products by partial matchings. Prove the pole and residual weight identity needed by `FermionPoleBudget`, then identify the signed sum over full matchings with the determinant in (4.1).
    - [x] Use `FermionLabel.basis↔increasing` to reindex the sum in `FermionPascal.inverse`. Combine the fixed-degree inverses into one left inverse on nonempty energy-bounded labels.
    - [x] Prove the energy shift of each field coefficient. Apply `FermionShiftBounds` to restrict the two intermediate sums, assemble the channels and remove the pairing with `CrossingInverse`.
    - [x] [Both channel counts of the finite shifted crossing obey the ratio bound](src/Arithmetic/FermionShiftedRank.agda) `((H+1)³·P)^{qf} ≤ 2^r · D*(H)^{pf+e}`, from the [two-sided cleared ratio](src/Arithmetic/FermionRatioTwoSided.agda) with explicit thresholds
    - [ ] Transport the integral identity to each field using [preservation of finite sums under coefficient maps](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Naturality.agda). Derive the shifted rank exponents separately from state-count asymptotics (Theorem 4.1).
  - [ ] Geometry of spectral prices (§§2–6)
    - [x] [Conditional bounds for natural-number charges](src/Arithmetic/TensorCharge.agda) and [finite kernel composition](src/Arithmetic/CrossingCharge.agda)
    - [ ] Prove that wire contraction is a local restriction. Use product prices and binary wire normalization to derive the triangle inequality.
    - [ ] Derive geodesic extension and joint convexity of placement. Combine these with shifted crossing and norm rigidity to prove the squared midpoint inequality and CAT(0) curvature for complete geodesic spectral spaces (Theorem 4.3).
    - [ ] Derive submodularity for intersecting site sets from the copying bound (Proposition 5.2). Use progression-free sets to restrict three triangle wires to a large diagonal.
    - [ ] Prove the projected triangle identity. Combine normalized averaging, convex-hull invariance and approximation by triangle support functions to obtain mean width on spectral flats (Theorem 5.3).
    - [ ] Combine the shifted upper bound with a lower bound from a spectral plane supplied by Theorem 1.2 to obtain the sharp common crossing exponent (Corollary 6.2).
    - [x] Conditional pieces of the spectral-plane argument: [partial transpose and its two-cut equivalence](src/Tensor/PartialTranspose.agda), [flattening is functorial for cut restriction](src/Tensor/CutFlattenFunctor.agda), [parallelogram bound for the crossing](src/Arithmetic/CrossingGeometry.agda), [abstract price-gap lemma](src/Arithmetic/PriceGap.agda), [star metrics give no saving](src/Arithmetic/StarNoSaving.agda), and [the certificate bound under a network factorization hypothesis](src/Arithmetic/SpectralCertificate.agda). Existence of a spectral plane (`HasNonTreeWireMetric`) and unconditional sharpness of Corollary 6.2 remain open.
  - [ ] Existence of spectral flats and Euclidean prices (§§7–16)
    - [ ] Extend [exact substitution under contraction](src/Arithmetic/WireRewrite.agda) to a bound on approximation gaps (Lemma 8.2). Under a maximal flat dimension, derive routing and approximation of tagged permutations.
    - [ ] Convert a squared-distance inequality valid at every spectral point into a wire expansion for a fixed motif (Theorem 12.1). Combine [selector consistency](src/Arithmetic/ConnectedSelector.agda), [diagonal summation](src/Arithmetic/SelectorCount.agda), [width grouping](src/Arithmetic/WidthBuckets.agda) and [payload splitting](src/Arithmetic/PayloadSplit.agda) to realize the resulting branch sum on a connected supply graph.
    - [ ] Combine port graphs and the six-party energy saving with motif conversion to prove iterated network compression (§13).
    - [ ] Combine descent, grid reuse and simulation to rule out a maximal flat dimension over finite fields (§§14–16).
    - [ ] Transfer flat existence to every field and construct isometry-invariant prices on real Hilbert spaces (Theorems 1.2, 6.1 and 1.1).

### Direct planar proofs

* [ ] [Tokuhiro Eto, *The Integers We Thought We Knew*](https://hexagonmath.org/pdf/2612.04265v1#page=8)
  - [ ] Shared restriction and interpolation lemmas (§§2–3, Lemma A.2)
    - [x] [Synchronize copies and absorb a scalar on one leg](src/Arithmetic/CopyRestriction.agda) for a nonempty leg set.
    - [x] [Contract two diagonal units on one shared label](src/Arithmetic/UnitFusion.agda). Either external shape may be empty, and the alphabet may be empty. With no external legs the value is q copies of 1. [A spectator factor passes through that identity](src/Arithmetic/UnitFusionClient.agda). The centre selector of [SquareWireSupply](src/Arithmetic/SquareWireSupply.agda) and the vector concatenation of [PayloadSplit](src/Arithmetic/PayloadSplit.agda) are not this contraction.
    - [x] [Extract a coefficient with a Vandermonde inverse](src/Arithmetic/EqualitySelector.agda) given separated nodes.
    - [x] [For integer weights on a subset of legs whose sum on the support lies in [0,D], select one level by evaluating at D+1 nonzero rational nodes](src/Arithmetic/LevelRestriction.agda), charging only the participating legs for the shared label ([UnitPowers](src/Arithmetic/UnitPowers.agda), [RationalLevel](src/Arithmetic/RationalLevel.agda), [LevelPower](src/Arithmetic/LevelPower.agda)).
    - [x] [For a polynomial degeneration with residual degree D, extract the leading coefficient of the nth power from nD+1 copies](src/Arithmetic/RationalBini.agda), via [constructive Bini interpolation](src/Arithmetic/Bini.agda) and [the kD+1-copy restriction](src/Arithmetic/RestrictionPower.agda).
  - [ ] Mean width for a preflat (Theorem 3.4, Appendix A.1)
    - [ ] Cut geometry for the supporting-line induction: [cover, crossing and seam](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CutGeometry.agda), [the clipped hull](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CutGeometryClipping.agda) (`Upper f (Hull V) ⇔ Hull Gen⁺` for any finite rational vertex list, with [extremes and intervals computed from the generators](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CutGeometryClipHull.agda)), [seam sites](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CutSeamSites.agda), [the cut step](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CutStep.agda) (Eto, Lemma A.8) and [finite hull bound](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/FiniteHullBound.agda). The [far-point excess](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/EuclidNewton.agda) bound needs only rational arithmetic with a square-root witness. Proved over ℚ without radicals: the [clip identity in any finite dimension](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ConvexClipTransport.agda) with explicit convex-combination witnesses (proportional transport; scalars ℚ, any ℚ-module, [ℚ^d instance](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ConvexClipTransportVec.agda)); the [projection-chain identity](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ProjectionChain.agda) `2·(max⟨u,p⟩ − min⟨u,p⟩) = Σ|⟨u,eᵢ⟩|` for polygons given as sorted edge lists, and its segment case; equality of the support functions of `{q−q′}` and of the zonogon `Σ[0,eᵢ]` ([PolygonSupport](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PolygonSupport.agda)); and [witness-style Euclidean lengths](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/EuclidLength.agda) with the Lagrange identity, triangle inequality and segment equality. The planar `clip` is derived from it in [ConvexClipPlanar](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ConvexClipPlanar.agda). Open: the zonogon identity as an equality of sets (needs a separation lemma or the edge-merge argument); the width calibration `W = ½·perimeter` (the repository has no polygon-level width functional with Minkowski additivity, and the Euclidean average over directions needs integration); planar separation [SEP](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/Separation.agda) and the four-point [splitting line](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/SplittingLine.agda) (both proved; the [splitting-line chooser](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/SplittingChooser.agda) is proved except the seam-extremes choice), the zonogon set equality [R26](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PlanarSeparationInstance.agda) (K + (−K) = Σ[0,eᵢ] for a sorted-edge polygon; proved, using [decidable hull membership](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PlanarHullDec.agda) from Carathéodory and [separation](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/Separation.agda)) as a hypothesis of the [width characterisation R27](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/WidthChar.agda) (W = ½·perimeter, proved conditionally; no concrete width functional yet) a concrete [polygon width model with the characterisation R27 instantiated](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PolygonWidth.agda) (for total lengths such as the taxicab length; the Euclidean instance and hull-level representation independence are open), the [hull of a polygon sum](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PolygonHull.agda) (conv A + conv B), the [seam extremes of a cut](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/SplittingSeam.agda), [A.6(b),(c) on edge lists](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/WidthLaws.agda) and [non-strict perimeter monotonicity R24 under clipping](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipPolygon.agda) (unconditional for the taxicab length; the Euclidean case needs the radical lengths, strictness is open); a `G`-valued `IsLength` (`CutStep`, `FiniteHullBound`, `CutSiteHull` and `CutSiteHullPrice` are now [generic over an ordered abelian group](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/OrderedGroup.agda), with an example in [ℚ√2](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/QuadraticLength.agda), but `EuclidLength` is still ℚ-valued); the universal `pair-length` (assumed; satisfiable in carriers with irrational values); and the cut tree (Eto, A.7–A.10). The recursion on the hull-reduced sets Y± is built and terminates ([CutTree](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CutTree.agda)); the nonnegativity of e along it is conditional on the existence of the splitting line (A.7(a)) and w Z± = w Y± (A.6(a)).
    - [ ] Clipped walks as polygons: [T-ordered rotation](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipRotateSorted.agda), [chord side h ≥ 0](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipChordSide.agda), [polygonization of the clipped walk](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipPolygonize.agda) and of the [cut-off walk](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipPolygonCut.agda), [generator set of the cut-off side](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipCutHull.agda). The planar cut witness ([`planar-witness-cut-gen`](src/Arithmetic/ClipWidthWitness.agda)) remains conditional on two hull equalities: a line meets the convex walk in the segment [x₁,x₂], and the sign vector and mask sites match the half-plane.
    - [ ] Side hulls of a cut: [a line meets the convex walk in the segment [x₁,x₂]](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipSegmentIn.agda); [hulls of both closed sides equal the generator hulls](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipSideHulls.agda) under a sign-link and a seam-site hypothesis. [Point-level cut tree and finite universe](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PointCutFlatten.agda); [node facts and the nonnegativity of e(Z)](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PointCutNode.agda) conditional on the geometric node record. The splitting-line chooser, crossing sites, hull-level widths and the price axioms remain to be connected.
    - [ ] [Hull as an intersection of supporting edge half-planes](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PlanarHullEdges.agda) for non-collinear finite sets (A.7(b)); collinear and singleton sets are not formalised.
    - [ ] A.10: [`Archimedean` for radical towers](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/RadicalArchimedean.agda), [perimeter monotonicity of nested polygons](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipChain.agda), [limit step over a carrier with roots](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/A10Limit.agda), [excess comparison, correcting the price comparison](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/A10Compare.agda), [edge-cut induction and cut construction on lists](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/EdgeCutLists.agda), [limit in a finite tower](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/A10Towers.agda). Assembled as [`a10`](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/A6toA10.agda) under the hypothesis record `A10Hypotheses`. Open: the A.9 facts and the geometric price law `geom` of `a10-edge′`, collinear S, and the collinear cut data. The carrier is done: [`Rad`](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/RadicalUnion.agda) has `HasRoots`, `NoInfinitesimals` and total Euclidean lengths. With `Rad` as carrier the hypotheses of [`a10-rad`](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/A10RadFinal.agda) are the price record, the excess comparison `cmp` and the collinear data. Final assembly: [`a10-all`](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/A10All.agda) under the hypothesis record `Hyps` (price laws, `Over.Hyp`, two bridges).
    - [ ] Width pipeline: [hull polygon of a point list](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/HullPolygon.agda) and [width on site masks](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/WidthMask.agda) (unconditional), [`CutData` for the crossings of a cut](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CutDataCrossings.agda) (unconditional), [`NodeGeom` fields from `wMask`](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/NodeGeomWidth.agda) (conditional on the price law, `hull-geom` and total lengths), [width identity](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PolygonWidthIdentity.agda), [`CircleIntegral` interface](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CircleIntegral.agda) (conditional; no integral constructed). A.7(b) is [closed for all nonempty lists](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PlanarHullCollinear.agda).
    - [x] [Finite radical towers](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/FiniteLengthTower.agda): a common tower with exact lengths for any finite list of rational vectors, and [clip perimeter for a polygon and a finite list of cuts](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipPerimeterFinite.agda); no single tower serves every cut.
    - [x] [Ordered domains](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/OrderedDomain.agda) and [radical towers ℚ[√d₁]…[√d_k]](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/RadicalTowerOrder.agda): decidable order, independence of radicands for every height, [Euclidean lengths and strict Minkowski](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/OrderedDomainLength.agda); [clip perimeter with relative totality](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipPerimeter.agda) and an [example in ℚ[√5][√2]](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ClipPerimeterTower.agda). A single tower holds only vectors whose squared norms have square roots in it.
    - [ ] Assume monotonicity under restriction, additivity on nonzero products, regrouping at equal positions and the Euclidean binary wire law. Derive the cost of a q-letter wire by comparison with powers of two.
    - [x] [Use level selection to copy a shared label](src/Arithmetic/CopyWitness.agda) and [price the copies](src/Arithmetic/CopyPrice.agda). [Prove submodularity on intersecting site sets](src/Arithmetic/CopySubmodular.agda) from [a copying inequality](src/Arithmetic/CopyPrice.agda) ([Eto A.3–A.4](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/Intersecting.agda)). [Adding sites with hull certificates preserves the label price](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/PathHull.agda) under the segment and order laws.
    - [x] [Filter triangle assignments using a supplied progression-free set](src/Arithmetic/TriangleSupport.agda) and [turn survivors into the three-filter coefficient identity on triangle wires](src/Arithmetic/TriangleWireMap.agda).
    - [x] [Construct the triangle packing](src/Arithmetic/TrianglePacking.agda) and [derive the half-perimeter bound](src/Arithmetic/TrianglePrice.agda) under explicit shared-label, restriction, grouping and wire price laws.
    - [x] [Sum weighted projected cuts](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ProjectionCutSum.agda), [keep a cleared convex combination between the endpoint projections](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/SegmentExtrema.agda), [extend both extrema through a finite hull](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ProjectionHull.agda), and [equate the span to the projected endpoint difference when both endpoints lie in the hull](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/SegmentWidth.agda). [A seam with supplied segment certificates has its label price from the collinear identity](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CutIntersectionPrice.agda). [Sites certified to lie in the hull leave that price unchanged](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/HullCutPrice.agda). The excess inequality, and the passage from the monoid equality to a propositional one, stay arguments.
    - [ ] Derive these price laws for the placed triangle and supply the seam and hull certificates for each cut.
    - [x] Preflat interface and price laws derived from it, with no sum law and no claim that a preflat exists: [the preflat record and derived price facts](src/Arithmetic/Preflat.agda), [adapters to copy and triangle prices](src/Arithmetic/PreflatAdapters.agda), [triangle wiring](src/Arithmetic/PreflatTriangleWiring.agda), [grouping from Kronecker triangles](src/Arithmetic/PreflatGrouping.agda) via [`kron-triangle`](src/Arithmetic/TriangleKronecker.agda), [partial-leg copy restriction](src/Arithmetic/PartialCopy.agda) and [slice regrouping](src/Arithmetic/PreflatRegroup.agda). [Binary squeeze](src/Arithmetic/BinarySqueeze.agda) and [Behrend's set with growing dimension](src/Combinatorics/BehrendCleared.agda) are checked. Open: a concrete `TensorWorld`, a preflat instance, the embedding hypotheses `emb-*`.
    - [ ] Finite Crofton price for rational sites (formal sum of Rad-weighted logarithms, lengths kept separate from prices): [sectors](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonSectors.agda), [completeness](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonComplete.agda), [weights](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonWeight.agda), [telescoping and cut terms](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonPrice.agda), [diagonal tensors](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonDiagonal.agda), [full-circle wire with the 1/4 calibration](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonWire.agda), [rays and scaling](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonRay.agda), [circle split](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonCircleList.agda). Open: the two-site wire theorem on the actual sector list, the width-convention identification, restriction, product and regrouping invariance, and the semantic order of formal sums. Formal-sum prices proved: [two sites](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonTwoSitePrice.agda), [three](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonThreeSitePrice.agda), [four, with a unimodality hypothesis](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonFourSitePrice.agda), [any number of sites for an EPR wire](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonSpectatorWireTheorem.agda), [any number of convex sites with all cuts of rank q: half the perimeter times λ(q)](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonDiagonalPrice.agda) (with [convex position ⇒ unimodal](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonConvexUnimodal.agda)), and [refinement invariance of the rays](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonRefineRays.agda). Cone order of the log carrier with antisymmetry by integer separation: [`LogConeSeparator`](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/LogConeSeparator.agda). Also proved: [carrier over ordered-group coefficients with evaluation map](src/Arithmetic/PrimeVecEvFrac.agda), [concrete tensor push and leg permutation](src/Arithmetic/TensorFlatteningFibre.agda), [arbitrary-cut ranks](src/Arithmetic/CutRank.agda), [position rank laws](src/Arithmetic/PreflatPositionLaws.agda), [per-sector duplicate-site invariance](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/CroftonDedupCuts.agda), coincident-site `price-dedup`, the general push law `PreflatPricePush.WithTotal.push` (both by Codex, not re-checked here), and a [restricted one-leg `Over.Preflat` instance](examples/agda/Arithmetic/PreflatPrimeVecK1Example.agda). The general [`Over.Preflat` instance](src/Arithmetic/PreflatCroftonInstance.agda) is assembled; zero, mul, wire and push are proved, mono holds given nonnegative sector weights (open: discharge that hypothesis).
    - [x] BC-10 / Q9, rank retention under two-error approximation (OpenAI, *Arithmetic tensor geometry*, Thm 2.1), in certified rational form: [kernel retention](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/KernelRetention.agda) (steps 1–2), [divisibility over ℤ](https://github.com/verify-right/agda-module-theory/blob/develop/src/Matrix/DeterminantDivisibility.agda) (step 3), [determinant bound](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/DeterminantBound.agda) (step 4), [`rank-retention`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Matrix/RankRetentionTheorem.agda) (step 5). Open: real log₂/√ chooser of the parameter and a Y that is not a shared-index product.
    - [x] Threshold n ≥ 9900 from the price gap: [SpectralThreshold](src/Arithmetic/SpectralThreshold.agda) (conditional on the price-gap hypotheses).
    - [ ] Prove that the normalized label cost minus half the perimeter is nonnegative and cannot increase under the supporting-line cuts of Lemma A.8. Add two distant points, cut back to the original hull and let the excess tend to zero. The finite width identity is Theorem 5.3 of the Euclidean preprint cited for [ProjectionWidth](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ProjectionWidth.agda).
  - [ ] From a preflat to a spectral point at positive width (Theorem 3.5)
    - [x] [Realize a sum of supplied local maps indexed by fixed-weight words](src/Arithmetic/BinomialGrouping.agda) using one copy per word.
    - [x] [Prove 1 + B(s, n) = (1 + n)^s and lift a product bound to B](src/Arithmetic/LabelPower.agda), including s = 0. [Transport a grouping across B](src/Arithmetic/PowerGrouping.agda). [Remove the label charge from a positive-power inequality](src/Arithmetic/PolynomialCharge.agda) when the charge of zero labels is at least the monoid unit.
    - [x] [Retain one nonzero entry in every positive legwise power](src/Arithmetic/NonzeroTensorPower.agda) when a product of nonzeros is nonzero.
    - [x] [Compare additive prices of a leading degeneration by the shared copy charge](src/Arithmetic/PreflatDegeneration.agda). The witnesses that positive powers are nonzero are arguments. No normalized price and no sum law are used.
    - [x] [Restrict an equal direct sum to the entrywise sum](src/Arithmetic/DirectSumFold.agda) by the fold matrix [I I] on each leg, including a zero dimension.
    - [x] [Derive the binary price step from direct-sum subadditivity and restriction monotonicity](src/Arithmetic/AdditiveSumBound.agda) by addition monotonicity. [DirectSumAdditivity](src/Arithmetic/DirectSumAdditivity.agda) then gives the normalized equivalence. Archimedean comparison and reflection along positive powers remain hypotheses.
    - [x] Construct the projections from the nth power of a block direct sum: [compute entries of the direct sum on left/right/mixed legs](src/Arithmetic/DirectEntry.agda), [split and merge vectors along a word, preserving order](src/Arithmetic/WordCoordinates.agda), [show mixed tags force a zero entry](src/Arithmetic/WordTagDelta.agda), and [select the entries with exactly k choices of the first block, reordered as a product](src/Arithmetic/WordShuffleProduct.agda). Assembling the restriction to `choose(n,k)` synchronized copies is open. That count is internal to these word modules.
    - [ ] Normalize by exponentiating price divided by width. Sum the n+1 binomial estimates to obtain superadditivity. For the reverse inequality add the padded groups in a balanced tree using the flat sum law — [the depth-d binary-tree price bound](src/Arithmetic/BalancedSumPrice.agda) is available, but not yet connected to the flat sum law here. The missing comparison and power-reflection laws are the spectral-point axioms cited in the theorem index.
  - [ ] Joint convexity and translation invariance of a flat (Theorem A.11)
    - [x] [Split a tensor slice by creation and annihilation](src/Arithmetic/FermionSplit.agda). The two terms add entrywise to the slice times an identity matrix.
    - [x] [Choose occupied and vacant states](src/Arithmetic/FermionPrescribed.agda) and [recover a nonzero entry in each term](src/Arithmetic/FermionSplitWitness.agda) for degrees strictly between zero and the number of modes.
    - [x] [Construct grouped local maps at endpoints and interior points](src/Arithmetic/CrossingRoute.agda) while fixing all spectator legs. [Check both signs over the integers](src/Arithmetic/FermionSplitExample.agda).
    - [x] [Bracket a rational target by adjacent binomial ratios](src/Arithmetic/DegreeBracket.agda) with a factor-four bound, [extract its interior witnesses](src/Arithmetic/DegreeInterior.agda) and [transfer a rational-approximation slack into two-sided factor-eight bounds](src/Arithmetic/DegreeSlack.agda).
    - [x] Transport the grouped maps to placements: [price each route by its two wire lengths after subtracting the base wire cost](src/Arithmetic/SplitCost.agda), [combine the four corner costs by max with one shared binary penalty](src/Arithmetic/SplitMidpointCost.agda), and [move a leg through an identity wire](src/Arithmetic/WireMove.agda). Bounding the binary sum penalty independently of the tensor power is open.
    - [ ] Approximate the real target ratio with controlled slack. Pass to powers, induct on moving legs and halve the mixed-corner weight to prove midpoint convexity — [the abstract dyadic-grid chord bound](src/Arithmetic/MidpointGrid.agda) is available but not yet applied here. Use Lipschitz continuity for general segments and boundedness along translation lines for invariance.
    - [x] [Clear denominators in the corner-halving identity and prove the common-error inequality with no sign premise on Γ](src/Arithmetic/CornerHalving.agda).
  - [ ] Universal square value for a preflat (Theorem 7.8)
    - [x] [Complete the two squares in the exponent and characterize equality at the cutoff](src/Arithmetic/SquareFilterExponent.agda), [multiply two filtered-sum results](src/Arithmetic/SquareFilterPair.agda) and [prove the converse at the diagonal cutoff](src/Arithmetic/SquareCutoffReverse.agda), with [cancellation under supplied entrywise weight inverses](src/Arithmetic/SquareWeights.agda).
    - [x] For q labels and nonzero rational weights on every pair of diagonal labels, introduce the centre as a fifth site: [the centre selector on four wire ends](src/Arithmetic/SquareWireProjection.agda), [the centre coefficient map realizing T_C](src/Arithmetic/SquareStar.agda), and [the restriction supplying the synchronized tensor S](src/Arithmetic/SquareWireSupply.agda). Cancelling the weights by reciprocals at the centre uses [SquareWeights.cancel](src/Arithmetic/SquareWeights.agda).
    - [x] [Extract two opposite wires of size q² at the leading degree](src/Arithmetic/SquareLeadingTerm.agda): all coefficients below degree 6n² vanish and the coefficient at 6n² is the two output deltas. Applying the bound to powers to match the upper bound of 4 log q remains open.
    - [x] [Commute coefficient extraction with a finite polynomial sum](src/Arithmetic/CoefficientSum.agda), [record the lowest degree of a product](src/Arithmetic/LeadingProduct.agda), [split a bounded degree sum into a live prefix and a zero tail](src/Arithmetic/ResidualDegree.agda), and [reindex a degree sum along a head digit and a residual tuple](src/Arithmetic/DegreeTuples.agda). List polynomials need a commutative ring. The digit split itself is additive; the library sum is stated for a commutative semiring.
    - [x] [Factor a product of independent finite node sums](src/Arithmetic/SquareFilterSum.agda) and instantiate it with the two diagonal filters.
    - [x] [Shift a coefficient by one diagonal monomial](src/Arithmetic/SquareMonomialShift.agda): it vanishes below the monomial degree and is the weight times the residual coefficient otherwise.
    - [x] [Keep a reciprocal witness under the fourth power of a nonzero rational square weight](src/Arithmetic/SquareWeightUnits.agda), including power zero.
    - [x] [Write the centre coefficient, after both diagonal monomials, as one double sum with a single total-degree test](src/Arithmetic/SquareCentreShift.agda). The node sums stay outside that identity.
    - [x] [Move both node sums outside the filtered centre sum](src/Arithmetic/SquareFilterInterchange.agda). The degree test does not use a node index, the separated factors are the paired diagonal filters, and the result is the coefficient of `SquareLeadingTerm`. The leading value is not recomputed.
    - [x] [Turn that coefficient agreement into the Lead hypothesis of the list-polynomial degeneration](src/Arithmetic/SquareLeadingAction.agda), including the off-wire vanishing `action-off` and the paired-identity factorisation. No degree upper bound is imposed. The five-leg action identity remains a parameter of this module. `SquareActionLead.At.leading` supplies it.
    - [x] [Evaluate the five matrices on the supplied tensor](src/Arithmetic/SquareActionCollapse.agda). `SquareActionCentre` eliminates the centre labels, `SquareActionPair` reduces the four vertex sums to two node sums, and `SquareActionLead.At.leading` is the leading term on every output. `At.restricted` instantiates the power restriction.
    - [x] [Restrict each five-leg power by (1 + k·6n²)⁴ shared copies](src/Arithmetic/SquarePowerRestriction.agda). The entrywise Lead hypothesis remains an argument. The alphabet is the one fixed by the leg dimensions.
    - [x] [Bound the additive price of that five-leg square by the source price](src/Arithmetic/SquarePreflatBound.agda) at cutoff 6n². One nonzero entry supplies the positive powers. No normalized price and no sum law are used. The alphabet stays the leg dimensions.
    - [x] [Factor a weighted square power across unequal alphabet sizes](src/Arithmetic/SquareAlphabet.agda) (`square-power`) and carry a supplied entrywise inverse through every power (`units`). The coefficient semiring is commutative.
    - [x] [Lift one alphabet comparison to the four-wire lower bound](src/Arithmetic/SquareAlphabetPrice.agda) (`Cost.Squares.lift`, Eto, Theorem 7.8, p. 34). The comparison, price congruence, power upper bound, wire grouping, monotonicity, growth, cancellation and the Archimedean law are assumptions.
    - [x] [Restrict a star centre onto any finite tensor](src/Arithmetic/StarRestriction.agda). The centre becomes a singleton (`prepare`). For a nonzero tensor, erasure and restriction monotonicity bound its price by the star.
    - [x] [Match the square price with the four-wire charge](src/Arithmetic/SquareValue.agda) (`Value.Bounds.exact`) when those laws hold for every positive alphabet with entrywise units, together with the star budget and ordered wire multiplication. The five-site comparison and logarithmic normalization remain open.
    - [x] [Prove the five-leg action](src/Arithmetic/SquareActionLead.agda). `At.leading` is `Lead (6n²)` of `SquarePolynomialMaps` on `SquareSupplyTensor.S` at every output, with value `SquarePairedTarget.U`. `At.restricted` instantiates the power restriction. The degree is `6n²`. Eto, Theorem 7.8, [pp. 33–34](https://hexagonmath.org/pdf/2612.04265v1#page=33). The node-block step sits in `SquareActionMatched`.
    - [x] [Transfer that leading relation to the supplied rational matrix](src/Arithmetic/SquareRationalLead.agda). `Inputs.entry-agrees` identifies the matrix with the weight, and `Leading.change` transports `SquareActionLead.At.leading`. At `n = 0` the degree-0 coefficient of the constant matrix `2` is `1ℚ`.
    - [x] [Instantiate the additive price comparison](src/Arithmetic/SquareConcretePreflat.agda). `Prices.At.compared` is `price U ≤ price (S C)` at `SquareActionLead.At.leading`, using the matched entry `1#`. The ordered monoid, the price laws and splitting of a zero product stay hypotheses. At `n = 0` over ℚ with price 0, the inequality is `0 ≤ 0`.
    - [x] [Compose the source restriction with that power restriction](src/Arithmetic/SquareSupplyPower.agda). `At.composed` restricts `⟨(1 + k·6n²)⁴⟩` copies of the powered wire-label source to the powered paired target. The legs stay a, a′, b, b′, O. At `n = 0` and `k = 0` the copy count is 1 and the single entry is `1ℚ`.
    - [x] [Pack the centre indices](src/Arithmetic/SquareCentrePacking.agda). [One nonzero entry of C keeps the supply tensor nonzero](src/Arithmetic/SquareSupplyAlive.agda), and [the source stays nonzero](src/Arithmetic/SquareSourceAlive.agda). [The radial star](src/Arithmetic/SquareRadialStar.agda) reorders entries with the centre last. [The centre-first order](src/Arithmetic/SquareStarOrder.agda) is the inverse permutation. The centre dimension is the number of legs, so neither reordering yields a price.
    - [x] [Identify the paired target with two diagonal pairs](src/Arithmetic/SquareDiagonalPairs.agda) and [split it into two q-letter targets](src/Arithmetic/SquareDiagonalSplit.agda). [The unit-factor section](src/Arithmetic/SquarePairProduct.agda) and [the source entry factorization](src/Arithmetic/SquareSourceProduct.agda) are entrywise. The source factorization is not a shape-level zip.
    - [x] [Bound the paired target by the source](src/Arithmetic/SquareSourceBound.agda): `price U ≤ price (source C)` under the existing price hypotheses and one nonzero entry of C.
    - [x] [Transport a dimension-1 index splice](src/Arithmetic/SquarePriceTransport.agda). [The four vertex legs of U](src/Arithmetic/SquareSingletonPrice.agda) are that instance. The radial centre is not covered. `relabel-price` and `merge-price` remain hypotheses.
    - [ ] Price the radial star by four unit wires and the two diagonal pairs by the wire law, and combine the bounds with the source bound. Proved from explicit price fields: [radial star](src/Arithmetic/SquareRadialPrice.agda), [diagonal pairs](src/Arithmetic/SquareDiagonalPrice.agda), [W(q)+W(q) ≤ P₅(U)](src/Arithmetic/SquarePowerPrice.agda), [source](src/Arithmetic/SquareSourcePrice.agda), [single-alphabet comparison](src/Arithmetic/SquareSingleAlphabet.agda), [upper bound](src/Arithmetic/SquareUpperPlaced.agda), [alphabet lift](src/Arithmetic/SquareAlphabetLift.agda) and [value equality](src/Arithmetic/SquareValuePlaced.agda). Conditional result: the chain takes one unplaced `price` per leg count, and those fields cannot all hold for a price that obeys the wire law (a two-leg identity tensor is a spoke of length 1 in the centre-first reading and half of a diagonal pair in the centre-last reading), so the interface is satisfiable only by degenerate prices such as the constant 0. [SquarePlacedValue](src/Arithmetic/SquarePlacedValue.agda) rebuilds the chain on placed prices, with the star priced at (O,a,a′,b,b′) and the source, pairs and wires at (a,a′,b,b′,O); [SquareUnplacedDegenerate](src/Arithmetic/SquareUnplacedDegenerateExample.agda) proves the collapse of the unplaced form. [RankPriceModel](src/Arithmetic/RankPriceModel.agda) instantiates the placed interface with the product, over the four sites, of the ranks of the flattening of a rational tensor along the legs placed at that site, and proves `price (square C) = 4 × ι (n+1)` for every (n+1)×(n+1) rational matrix C with an entrywise inverse ([example](src/Arithmetic/RankPriceModelExample.agda)). The model discharges the placed interface fields (`kept`, `merge`, `shared` with charge 4, `end4`, wire law, pairs) over ℚ, and those proofs depend on the nonzero-entry hypotheses of `merge`. The model is a rank price, not the arithmetic price of Eto's Theorem 7.8; identifying them is the remaining step. Also assumed for the general chain: an end-to-end separated alphabet of length 4q−3. Eto, Theorem 7.8. [Blockers](docs/SQUARE-ACTION-QUEUE.md#placed-prices-and-the-square).

### Arithmetic comparison

* [ ] [Two-site comparison and arithmetic preorders](docs/TENSOR-ROADMAP.md#two-site-arithmetic-comparison)
  - [x] [Finite Smith comparison](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/AdelicComparison.agda) with explicit valuation and minor witnesses.
  - [ ] Group all legs at each of two sites. Reduce the rational matrix to an identity block and back to derive distance times log rank (Eto, Theorem 3.12).
  - [x] [Prove divisibility of minors from rank loss under congruence](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/MinorCongruence.agda) and [combine different approximants at distinct primes in one Smith index](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/MinorPrimePower.agda).
  - [ ] Combine the resulting product with [the Smith index bound](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithAMGM.agda). Reuse the minor lemma after clearing denominators in OpenAI Theorem 2.1 below.
  - [x] [Select Kronecker minors](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/KroneckerMinor.agda) and [compute determinants of Kronecker powers](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/KroneckerDeterminantPower.agda).
  - [x] [Send an invertible sandwich of a rectangular identity block to the two factors of the normal form](src/Arithmetic/TwoSiteSplitFactors.agda), including rank 0. [The normalized price of the original matrix is that rank](src/Arithmetic/TwoSiteNormalPrice.agda). [Scale a rational diagonal onto the block](src/Arithmetic/SmithRationalBlock.agda). [Transport an integer Smith equivalence to ℚ along z ↦ z/1](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithChangeOfScalars.agda); the divisibility chain is not transported. [The rational price equals the number of Smith pivots](src/Arithmetic/SmithRankPrice.agda), the rank used by [RankLossThreshold](src/Arithmetic/RankLossThreshold.agda). `Normalized 2` and antisymmetry stay hypotheses. The 1×1 zero matrix has price `0 × 1#`. [Every admissible height and exponent inherits the budget](src/Arithmetic/RankThresholdFamily.agda). [A supplied failure of one approximant excludes the list](src/Arithmetic/RankBudgetContradiction.agda).
  - [ ] Choose a valuation-minimizing maximal minor for each prime. Apply the power formula and let the relative ranks of the approximants decay to obtain the two-site estimate (Eto, Proposition 5.5). [Strengthened multi-prime Smith comparison](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithComparison.agda) proves the finite case by integral compression instead, avoiding the separate valuation-minimizing minor search; [compressed power bounds](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithPowerBudget.agda) support it. The rational form is proved: [uniform ratio](src/Arithmetic/UniformRankRatio.agda), [decay ratio](src/Arithmetic/RankDecayRatio.agda), [energy bound](src/Arithmetic/EnergyRankDecay.agda), [two-site power price](src/Arithmetic/TwoSitePowerPrice.agda) and [transfer](src/Arithmetic/TwoSiteTransfer.agda). A [rational certificate](src/Arithmetic/EnergyCertificate.agda) (A,B) with A < B·rk X and an integer power comparison replace exp and log. The price-level energy hypothesis and the identification of the approximant's price with its rank stay inputs. Rank over ℚ: [computable rank](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalRankCompute.agda), [monotonicity under products and reindexing](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalRankMono.agda) and [rk(A⊗B) = rk A · rk B](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalRankKronecker.agda).
  - [x] [Bound a Chinese remainder lift given multipliers and price laws](src/Arithmetic/CRTPriceBound.agda) (Eto, Lemma 6.3), and [absorb its prime-count multiplier into a slightly larger exponential rate past an explicit threshold](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/CRTLoss.agda).
  - [x] Compare sign restrictions on integral tensors (Eto, Theorem 4.3): [bound each output entry of a sign-restricted action by the input's ℓ₁ norm](src/Arithmetic/SignEntry.agda) (E3), [the ℓ₁ norm is multiplicative under Kronecker products and powers](src/Arithmetic/SignNormPower.agda), [expand an integer as k signed binary digits](src/Arithmetic/SignedDigits.agda) (E4), [count the resulting terms exactly](src/Arithmetic/SignTermCount.agda) and [bound the discarded high-height terms](src/Arithmetic/SignTail.agda). The dyadic restriction preorder ⪯M ([definition](src/Arithmetic/DyadicRestriction.agda), [reflexivity](src/Arithmetic/DyadicRestrictionRefl.agda), [transitivity](src/Arithmetic/DyadicRestrictionTransitive.agda)) and its [⊗ compatibility over bounded entry height](src/Arithmetic/DyadicRestrictionOtimes5.agda) are proved; correspondence with the paper's Definition 5.1 is unresolved and ⊕ compatibility at the approximation level is open. Keep the [ordinary versus modular restriction question](docs/TENSOR-ROADMAP.md#research-questions) separate.
* [ ] [Arithmetic tensor geometry](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
  - [ ] Rank across one cut under a norm error and a divisible error (§2)
    - [x] [Integer matrix decompositions and decidable relative error tests](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/TwoError.agda), with [squared Frobenius norms of Kronecker products and powers](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Frobenius.agda)
    - [x] [Lower bound on residual energy](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/Retention.agda) given a scaled kernel projector satisfying the diagonal and trace equations
    - [ ] Decompose the flattening of a product of shared labels into disjoint identity blocks after removing zero rows and columns. Select a block with small relative error and construct its kernel projector.
    - [ ] Use a nonzero minor from [rational determinantal rank](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalRank.agda). Bound its absolute value below by divisibility and above by the Frobenius norm to obtain Theorem 2.1.
  - [ ] From ordinary to modular spectral points (§§3–5)
    - [ ] Reuse ordinary spectral comparison, scalar extension and the curvature argument based on the fermionic crossing above. Extend the shared-label formula from whole Euclidean flats to convex regions (Theorem 4.2).
    - [ ] Prove that dyadic approximation defines a semiring preorder. Track denominator loss and growth of the small error under local maps using [integer height bounds](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/HeightCalculus.agda).
    - [ ] Characterize this preorder by weak inequalities at every modular spectral point (Lemma 5.3). Show that comparison in any even radix implies binary comparison.
    - [ ] Preserve modular monotonicity when inserting points on segments and passing to a complete geodesic extension. Derive a uniform cube obstruction if the next flat dimension is missing.
  - [ ] Two-error bounds and existence of modular flats (§§6–15)
    - [ ] Assuming a modular k-flat, pass from high-precision approximations to modular comparison. Use boundary flux and wire tests to bound the cost of approximating shared labels (Theorems 6.1 and 8.1).
    - [ ] Derive the correlation bound by averaging signs and permutations of shared labels (Theorem 8.3).
    - [ ] Extend [exact wire substitution](src/Arithmetic/WireRewrite.agda) to dyadic templates. Group small corrections before expanding divisible terms, whose magnitudes can be arbitrarily large (Corollary 5.11 and Lemma 9.2).
    - [ ] Under cube exclusion, combine compression, tagged routing and descent to contradict the lower bound in the current dimension. Conclude that modular flats exist in every finite dimension (Theorem 5.8).
    - [ ] Extend the modular plane’s ordinary rational evaluations to complex tensors. Combine the flat diagonal law and the two-error bound to obtain Theorem 1.1 and its per-copy consequence.
  - [ ] Arithmetic transfer and circuit bounds (§§16–17)
    - [ ] Derive the single-cut transfer bounds from Theorem 2.1 using trace integrality, rounding and place constraints (Theorem 16.5 and Corollary 16.8).
    - [ ] Prove the number-field covering estimate and archimedean transfer. For finite-prime transfer, supplement [exact interpolation](src/Arithmetic/VandermondeInverse.agda) with coefficient bounds on sets of positive measure (Theorems 16.4 and 16.7).
    - [ ] Construct polynomial certificates for two-phase circuits under the controller, follower and approximation hypotheses of Lemma 17.1.
  - [ ] Gaussian cut formula for abelian codes (Appendix A)
    - [x] [Subgroup cut rank over finite fields](src/Group/SubgroupRank.agda) and [factorization of successive observation counts](src/Group/SuccessiveObservationsChain.agda)
    - [ ] Construct digits readable from individual symbols and a decoder for feasible prefixes. Use [summation by parts](https://github.com/verify-right/agda-module-theory/blob/develop/src/Finite/Abel.agda) to relate projection order to cut weights, then prove the Gaussian formula by extrusion and averaging.
  - [ ] Scored exterior powers (Appendix B)
    - [ ] Use the [fixed-degree subset basis](src/Arithmetic/FermionBasis.agda) to group determinant columns by color. Track the permutation sign when splitting a sector into two blocks and prove the finite-length estimate.
    - [ ] Prove span invariance at equal position and score, then submodularity for lists whose common inputs span the ambient space. Lift the scalar support formula to the expected maximum over column bases (Theorem B.1).

* [ ] Finite constructive tools for rank, valuations and resource observations ([theorem index](docs/THEOREM-INDEX.md))
  - [x] [Specialization profiles of polynomial matrices](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/SpecializationProfile.agda): rank, orders of invariant factors, minor orders, degree budget; [direct sums](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/SpecializationProfile/DirectSum.agda), [Kronecker products](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/SpecializationProfile/Kronecker.agda) and generating polynomials
  - [x] [Finite jets](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/JetCokernelTorsion.agda): `jetDim` is the rank of the block Toeplitz matrix of A mod t^L (`JetRankSmith`); image basis (`JetImageBasis`); K-length of coker T_L(B) is (m−rk)·L + Σ min(σᵢ,L), and (m−rk)·L + δ when all σᵢ ≤ L. Not proved: identification with M/t^L M as a K[t]-module
  - [x] [Partition rank](src/Tensor/PartitionRank.agda) with [restriction](src/Tensor/PartitionRankRestrict.agda) and [field-extension descent](src/Tensor/PartitionRankExtension.agda); [bias under restriction](src/Tensor/AnalyticBiasRestrictMulti.agda) and [bias of a sum over F₂](src/Tensor/AnalyticBiasF2.agda)
  - [ ] [Halving driver](src/Tensor/HalvingDriver.agda): conditional on an explicit halving step; proved for matrices against the real zero count and partition rank. Bias of sums over F_q is proved in counting form; the ring-valued character statement over ℤ[ζ_p] is open
  - [x] [Sparse-factor calculus](src/Matrix/SparseFactor.agda); [maximal-rank compression over a field](src/Matrix/MaximalRankCompressionField.agda) with r + 2 nodes
  - [x] [Boolean quotient](https://github.com/verify-right/agda-polynomial-algebra) and [cylinder calculus](src/Tensor/Cylinder.agda); [interpolation at unit-separated nodes](https://github.com/verify-right/agda-polynomial-algebra)
  - [x] [Plücker and ultrametric exchange](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/PluckerExchange.agda), [cleared divided differences](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Arithmetic/DividedDifference.agda), [rank form of the Smith AM–GM bound](src/Arithmetic/RankDropModP.agda), [big Dwork criterion](src/Arithmetic/BigDworkSufficient.agda)
  - [x] [Newton–Girard](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/NewtonGirard.agda), [tripartite margins and cycles](src/Algebra/TripartiteCycles.agda), [forest incidence inverse](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/ForestIncidence.agda), [paired content](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/PairedContent.agda), [type counting bounds](src/Arithmetic/TypeCountingLower.agda), [residuation](src/Lattice/ResiduationLift.agda)
  - [x] [Torsion of relative simplicial homology as a gcd of minors](src/Arithmetic/RelativeSimplicialHomology.agda), with [the two torsion factors of a set of simplices](src/Arithmetic/PairedSimplicialTorsion.agda), the [gcd formula (6.1)](src/Arithmetic/PairedTorsionFormula.agda), restriction criterion (6.2) over [ℤ/p^h](src/Arithmetic/PairedContentModular.agda) and [ℤ_(p)](src/Arithmetic/PairedContentLocal.agda) ([tutorial](docs/RelativeHomologyTorsion.md))
  - [x] [Coefficients of symbolic minors](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SymbolicMinorCoefficient.agda) (content of the minors of A·diag(wₑxₑ)·Bᵗ), [counting form of character orthogonality over F_q](src/Tensor/AnalyticBiasCharacter.agda) and [power sums over a prime field](src/Arithmetic/FinPrimeFieldPowerSum.agda)
  - [x] [Matroid intersection min–max](src/Combinatorics/MatroidIntersection.agda) (cardinality): shortest augmenting paths, an optimiser returning a common independent set and a dual certificate, [graphic instance](src/Combinatorics/GraphicMatroid.agda); [graphic matroid rank and augmentation](src/Combinatorics/GraphicRank.agda). [Slice rank](src/Tensor/SliceRank.agda) with [the diagonal lower bound srk(Δ_d) = d](src/Tensor/SliceRankLower.agda)
  - [x] [Valuated matroids](src/Arithmetic/ValuatedMatroidLocal.agda): local optimality implies global optimality, [for minor valuations of an integer matrix](src/Arithmetic/ValuatedMatroidMinor.agda), with a local-search optimiser
  - [x] [Typed resource observations](src/Algebra/ResourceObservation.agda) with instances for partition rank, sparse factors, cylinders and specialization profiles; no universal spectral price is claimed

### Rank, Specht modules and approximation (Chen–Yuan and related)

* [ ] Asymptotic rank and slice rank
  - [x] [W-power lower bound at border and exact tier](src/Tensor/WPowerMinor.agda) (AR-4); [Vandermonde supply, hitting set and integer inverse height](src/Arithmetic/VandermondeInverse.agda) (AR-8, bounded integer entries); [rate transfer and Sym^n bound](src/Tensor/RateTransferSym.agda) (AR-9, partial; [factor reordering and block bound](src/Tensor/FactorPermutationBound.agda)); [counting step](src/Tensor/SliceRankSum.agda) with [slice rank is subadditive, not submultiplicative](src/Tensor/SliceRankKronCounterexample.agda) (AR-12/14, partial)
  - [x] [One-term border degeneration is an exchange](src/Tensor/BorderOneExchange.agda); [pencil specializations](src/Tensor/PencilSpecialize.agda) (diagonalizable, Jordan, singular) and the [x²+y² obstruction over ℚ](src/Tensor/PencilObstruction.agda) (AR-13, partial)
  - [ ] Open: AR-9 double blocking, AR-11 EPR extractions, AR-12 flush link, AR-13 singular reduction and discriminant chain, AR-14 Q(W)=1, AR-10, AR-15–18
* [ ] Specht modules and Harder–Narasimhan uniqueness
  - [x] [Euclidean slope, Stuhler/HN basis extension and saturation](src/Arithmetic/EuclideanSlope.agda); `supermodular-saturated` over ℤ (CY-01, CY-02), [`hn-unique-ℤ`](src/Arithmetic/HNIntegerLattice.agda) for saturated sublattices of ℤⁿ up to span equality (CY-07)
  - [x] Rectangular Specht modules: standard basis, Garnir straightening, Gram determinant, invariant reconstruction (S1–S5, I1–I4)
  - [x] [Irreducibility over ℚ](src/Arithmetic/SpechtRational.agda) (`specht-irreducible`, S7) from [connectivity of the standard-tableau graph over ℤ](src/Arithmetic/StandardTableauConnected.agda)
  - [ ] Open: Jucys–Murphy diagonality and general det G (S8c/d), characteristic p (I-track), unequal-height covariance (CY-03), `Merge` hypothesis (CY-07)
* [ ] Approximate restriction, torsion and valuations
  - [x] [Dyadic approximate restriction](src/Arithmetic/DyadicWeightedSelection.agda): preorder, ⊗, exact ⊕, rounding, copy count, pivot (Q3, steps 1–4)
  - [x] [Local subrank, easy direction over ℤ₍ₚ₎](src/Tensor/LocalSubrank.agda) (PT-4, plus a weaker converse giving nonvanishing minors); [ramified valuation interface](src/Arithmetic/RamifiedValuation.agda) (QI-3); [defect laws for Smith kernels](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithKernelDefect.agda) (Q10)
  - [ ] `small-block` proved; open: Q3 `zero-target`, `uniform-pad`; PT-4 total-unimodular iff; QI-3 ring laws and digit bridge

### Applications

- [x] [Finite lattice examples](src/Lattice/ValuedExample.agda)
- [x] [Code geometry](src/Group/CodeCut.agda)
- [x] [Constructive border-rank lower bound from flattenings](src/Tensor/BorderFlattening.agda)
- [ ] [Quantum error correction](src/QEC/ProductDistance.agda) — product-distance bounds and [CSS cleaning](src/QEC/CSSCleaning.agda); general theory incomplete
- [ ] General arithmetic-geometric applications

### Related research with different hypotheses

- [Common apartments](src/Filtration/Apartment.agda) give explicit weighted Euclidean coordinates for filtrations. The spectral curvature proof must work without assuming Euclidean coordinates.
- [Lattice submodularity](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/Submodular.agda) uses a modular valuation. Shared-label prices require a copying inequality on site sets.
- [Integer diagonal restriction](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/DiagonalCriterion.agda) classifies two-sided matrix maps by divisibility. Multipartite restriction requires a separate linear map at each party.
- [Resource composition](src/Algebra/ResourceComposition.agda) supplies additive work budgets for `TensorCharge.pipeline`. Its error recurrence does not establish a spectral approximation gap.

## Scripts

- [gen-m3-example.py](scripts/gen-m3-example.py) - generates lattice examples
- [gen-hn-m3-examples.py](scripts/gen-hn-m3-examples.py) - generates HN examples
- [multiplicity_dims.py](scripts/multiplicity_dims.py) - computes multiplicity-code dimensions

## Dependencies

```sh
find src -name '*.agda' -exec agda {} \;
```

| Library | What this one takes from it |
|---|---|
| [agda-linear-algebra](https://github.com/verify-right/agda-linear-algebra) | matrices, rank, Smith normal forms, presentations, finite tensor algebra |
| [agda-module-theory](https://github.com/verify-right/agda-module-theory) | linear maps, complexes, lengths of cokernels, arrangements, slopes |
| [agda-convex-geometry](https://github.com/verify-right/agda-convex-geometry) | hulls, cuts, polygons, Euclidean lengths, ordered domains |
| [agda-polynomial-algebra](https://github.com/verify-right/agda-polynomial-algebra) | polynomials and finite sums |
| [agda-number-theory](https://github.com/verify-right/agda-number-theory) | valuations, prime exponents, prime fields |
| [agda-probability](https://github.com/verify-right/agda-probability) | finite counting, matrices over semirings, tail bounds |

Here we develop their geometric and arithmetic applications.

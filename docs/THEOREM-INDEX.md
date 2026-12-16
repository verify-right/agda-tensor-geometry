# Theorem index

Every entry is machine-checked in Agda with `--safe --without-K`, with no postulates and no holes. All results are constructive. "Example" means an executable check by `refl`. The tutorial derivations are in `ATG-TEXTBOOK.md`; build instructions are in `REPRODUCING.md`.

## Lattices and Harder–Narasimhan series

| Module | Result |
|---|---|
| `Lattice.Valued`, `Lattice.ModularLaw` | Modular ℕ-valuation; in a strictly valued lattice `m ≤ c ⇒ (x∨m)∧c ≈ m∨(x∧c)`. |
| `Lattice.Interval` | Second isomorphism theorem `[x∧y, y] ≅ [x, x∨y]` for strict modular valuations. |
| `Lattice.Submodular`, `Optimize.Extremal` | Gap submodularity defect; minimizers of a submodular function are closed under ∧, ∨ (greatest and least exist). |
| `Lattice.Maps`, `Lattice.ApproxLift`, `Lattice.ExponentVectors` | Contraction of relative size under monotone maps; approximate lifts; the divisor lattice of exponent vectors. |
| `Lattice.JointGrade`, `Lattice.Polarization` | Joint-grade matrix of two chains; `D2 = ‖·‖²ʳ + ‖·‖²ᶜ − 2·pair`. |
| `HN.Slope`, `HN.Covers`, `HN.Series`, `HN.FiniteProducer` | Slopes, semistability, HN certificates, a finite producer. |
| `HN.Threshold`, `HN.ThresholdArith` | Greatest and least maximizers of `D − tρ` along an HN series. |
| `HN.Uniqueness`, `HN.Chainwise`, `HN.Flag`, `HN.Objective` | Dominance and uniqueness; chainwise bound; HN flag with integer grades; objective gap `J(F) − J(H) = D2 + 2(pair − ID(F)) ≥ D2 ≥ 0`. |
| `HN.WeightedDegree` | Weighted meet degrees are supermodular. |
| `Lattice.Opposition`, `Lattice.Splitting` (+ examples) | Opposition ⇔ vanishing quadratic defect; reflected moments, equal norms, negative pairing; splitting defect `δ ≥ 0`, zero iff split (strict valuation). |
| `Tensor.RankOne` (+ example) | Coordinate-exchange criterion for rank one over a field: pure tensors satisfy it; an exchange-closed tensor is zero or an explicit product, found by finite pivot search. |
| `Optimize.M3Orbit`, `HN.M3*Example`, `Lattice.*Example`, `Presentation.F2Example` | Examples on M₃ and F₂²: orbit objective, HN series, joint grades, objective gap (pair = −1, ID = −3, D2 = 17, J(F)−J(H) = 21 = 17 + 2·2). |

## Linear presentations and relations

| Module | Result |
|---|---|
| `Presentation.Subspace`, `Join`, `JoinDimension`, `KernelRestriction`, `RankZero` | Lattice of kernel-presented subspaces; meet = stack, join via annihilator; dimension of join; `nullity [R;S] = nullity (S·K_R)`. |
| `Presentation.Image`, `Presentation.Duality` | Image–annihilator duality `z ∈ col J ⇔ N z = 0`; annihilator duality for pp-images. |
| `Presentation.Compose` | Elimination of the intermediate variable: `project`, `reconstruct` (mutual implication, not equivalence of witnesses). |
| `Presentation.SignedDuality` | Signed dual `D(R) = {(u,v) | ∀(x,y)∈R. x·u = y·v}` of `R = ker[A B]`: `D(R)` is the image `(Aᵀλ, −Bᵀλ)` (`dual-sound`, `dual-complete`); `D(D(R)) = R`; `D(id) = id`; `Presentation.SignedComposition`: `D(S∘R) = D(S)∘D(R)`; `Presentation.SignedDualityExample`: F₃ sign check; `Presentation.SignedParallel`: `D(R₁∥R₂)`. |
| `Presentation.BlockRank` | `rank P + rank R ≤ rank [[0 R]; [P Q]]` for block-triangular matrices (two-step case of the block-diagonal rank bound). |
| `Presentation.GradedRank`, `GradedDimension` | Staircase rank bound for any number of grades; `nullity H = rank(π·K_H) + nullity[H;π]`. |
| `Arithmetic.GhostLift`, `GhostLiftExample` | `p^L ∣ w_m(x) − w_m(y)` when `p ∣ x_i − y_i` for `i < L ≤ m+1`; `p^(j+1) ∣ a−b ⇒ p^(j+2) ∣ aᵖ−bᵖ`. |
| `Group.SuccessiveObservations`, `SuccessiveObservationsExample` | `|im(f,g)| = |im f|·|g(ker f)|` for homomorphisms of finite groups. |
| `Arithmetic.WeightedPolynomial`, `WeightedPolynomialExample`, `WeightedPolynomialTaylor` (`coeff-taylor`, `kernel⇒divides`, `vanishing-divisible`) | `vanishing-polynomial`: `m < n` gives a primitive polynomial of degree ≤ t with vanishing Hasse observations of orders `< m` at `x`. |
| `Arithmetic.SymmetricPower`, `SymmetricPowerExample`, `HomogeneousSubstitution`, `PolynomialBounds` | `Symⁿ I = I` and `Symⁿ(AB) = Symⁿ A · Symⁿ B` over any commutative ring (`sym-id`, `sym-comp`); multiplicativity of homogeneous substitution; degree and valuation bounds of products; numerical checks of the determinant identity over ℤ. |
| `Arithmetic.SymmetricPowerTriangular`, `SymmetricPowerDeterminantRegular`, `SymmetricPowerDeterminantGeneral`, `SymmetricPowerHom`, `SymmetricPowerDeterminant` | Triangularity and diagonal of `Symⁿ A` when `c = 0` or `b = 0`; `det Symⁿ A = (det A)^(n(n+1)/2)` when `a` is regular (fraction-free elimination), then for every 2×2 matrix over every commutative ring (`SymmetricPowerDeterminantGeneral.det-sym`): apply the regular case to `A + X·e₁₁` over `R[X]` and specialise by the constant-term homomorphism (`Symⁿ` and `det` commute with ring homomorphisms). `SymmetricPowerDeterminant` is the case R = ℤ. |
| `Arithmetic.SymmetricPowerDivisibility` | `ξ ∣ b ⟹ ξ^(j∸i) ∣ (Symⁿ A)ᵢⱼ` and `ξ ∣ c ⟹ ξ^(i∸j) ∣ (Symⁿ A)ᵢⱼ` over any commutative ring, with explicit quotients. |
| `Arithmetic.WeightedBasis`, `WeightedBasisOptimal`, `WeightedBasisConverse`, `WeightedBasisExample` | Fraction-free Cramer identity; `exchange-optimal`: one-row exchange certificate ⇒ `score C ≤ score X` (p prime, weights in ℕ); converse: `score⇔exchange`, `one-row-optimal`. |
| `Presentation.Fibre` | Witness count `q^nullity(M)` or 0 (`contraction`). In characteristic p the weighted count may vanish while the composite is inhabited. |
| `Relation.Witness`, `Relation.Multiplicity` | Associativity, unit laws and interchange as isomorphisms of witness types; parallel multiplicity is the Kronecker product. |
| `Relation.Difunctional`, `Tensor.RelationRank` | Difunctional relations are class-equality; flattening rank = number of classes. |
| `Group.CodeCut` | Subgroups of `A×B` are difunctional; fibres are cosets of `K_A`, `K_B`; `n·|C| = |X|·|Y|`. |
| `Group.SubgroupRank`, `Group.SubgroupRankExample` | Flattening rank of a subgroup indicator is `n = |X||Y|/|C|` over every field; example `ℤ/4ℤ`, `C = {y = 2x}`, `F₂`. |

## Integer arithmetic

| Module | Result |
|---|---|
| `Arithmetic.Profile`, `Domination`, `Matching`, `Hall`, `HallGeneral`, `Tensor`, `TailCount` | Cumulative profiles, domination `⊴[r]`, divisibility matchings, Hall's criterion (sorted and unsorted), tensor-product profiles, tail counts. |
| `Arithmetic.PrimitiveKernel` | A `t×s` integer matrix with `t<s` has a kernel vector whose coordinates have no common divisor but ±1 (via `Integer.Smith`). |
| `Arithmetic.DiagonalNecessity` | `diag(p^a) = L·diag(p^b)·R` over ℤ (p ≥ 2) implies `#{aᵢ<k} ≤ #{bⱼ<k}`. |
| `Arithmetic.Positions`, `MatchingInjection` | A matching `as ⇝′ S` is an injection σ of positions with `S[σ i] ≤ as[i]` (reinsertion by `up`/`down`, the ℕ form of `punchIn`/`punchOut`). |
| `Arithmetic.DiagonalSufficiency`, `DiagonalCriterion` | Injection σ gives explicit `L`, `R`; `cum as k ≤ cum S k ∀k` ⇔ restriction, with the copy-cost form `as ⊴[r] S`. |
| `Arithmetic.DiagonalRestriction`, `Arithmetic.DiagonalTensor` | The same criterion for `Tensor.Restriction.Restricts` of diagonal tensors: order 2, then every order ≥ 2 (sufficiency also at order 1), with copy-cost form. |
| `Arithmetic.SmithResidue` | Smith columns with `q ∣ dᵢ` form an independent family (mod p) in the locus `{w | A w ≡ 0 mod q}`. |
| `Arithmetic.DeterminantBudget` | `Σ aᵢ ≤ Σ_{j<N} δⱼ` from residue-locus bounds. |
| `Arithmetic.SmithDeterminant`, `SmithValuation`, `SmithBudget`, `SmithValuationExample` | `det A = ±∏ dᵢ`; for prime p and `det A ≠ 0`, `v_p(det A) = Σ v_p(dᵢ)`; `v_p(det A) ≤ Σ δⱼ`. Example: Smith diagonal (2, 6, 12), `v₂ = 4`. |
| `Arithmetic.DeterminantRowPower` | `b^eᵢ` dividing row `i` gives `b^(Σeᵢ) ∣ det M`. |
| `Arithmetic.WeightedCutoff`, `WeightedKernel`, `WeightedKernelExample` | Weighted inequality ⇒ least cutoff with more columns than rows ⇒ primitive kernel vector with triangular support; example returns `(−1, 1, 0)` at cutoff 0. |
| `Arithmetic.DeterminantGrading`, `DeterminantValuation` | Graded determinant bound `det-grade` for any filtration (degree or valuation), balanced-inequality form, and `p^K ∣ det A` from permutation-term valuations; generalizes `DeterminantRowPower`. |
| `Arithmetic.IntegerFermat`, `IntegerDwork` | `fermat`: `p ∣ a^p − a` over ℤ; `dwork-iff`, `dwork-complete`, `ghost-injective`, `round-trip`: integer Dwork criterion with unique coordinates (textbook §24). |
| `Arithmetic.TruncatedInverse`, `HermiteInterpolation` | `inverse-mod`: inverses modulo `Xⁿ`; `hermite`: jets of any data attained at degree `< Σ mᵢ` for separated nodes (textbook §25). |
| `Arithmetic.ExteriorSquare`, `ExteriorSquareComposition`, `Finite.SumRing` | `∧²B = I` iff `B = cI`, `c² = 1` (n ≥ 3); `wedge²-mul`: `mn (A·B) i k j l = Σ_{r<s} mn A i k r s · mn B r s j l` over any commutative ring (2×2 Cauchy–Binet); `split-pairs`: double sums of diagonal-vanishing functions reduce to pairs `r < s`. |
| `Arithmetic.MultilinearAct` | `zeta-act`, `mobius-act`: the coefficient↔evaluation transforms of `Polynomial.MultilinearTransform` (agda-polynomial-algebra) are `Tensor.Finite.act` of the 2×2 matrices `[[1,0],[1,1]]` and `[[1,0],[−1,1]]` on every leg, over any commutative ring. |
| `Arithmetic.TensorInterpolation` | `act-iso`, `act-iso′`: if a d×d matrix L has a two-sided inverse N then `act (L,…,L)` on tables over [d]ⁿ is inverted by `act (N,…,N)` (from `act-comp`, `act-id`). `Arithmetic.MultilinearAct.zeta∘mobius-act` recovers the zeta/Möbius round trip from it (d = 2). Hermite/Vandermonde local maps are the intended instances. |
| `Arithmetic.GradedMap` | Associated graded of a filtration-preserving matrix over a commutative semiring: `gr-I`, `·-preserves`, `gr-·` (gr(A·B) = gr A · gr B), `gr-inverse` (A·B = I with A, B preserving ⇒ gr A · gr B = I). |
| `Arithmetic.SquareInverse` | `right⇒left`: a right inverse of an injective square matrix over a commutative semiring is a two-sided inverse (no determinant). Used by `Arithmetic.VandermondeInverse.NV`. |
| `Arithmetic.VandermondeInverse` | The Vandermonde matrix `V i k = aᵢᵏ` at nodes with pairwise unit differences has an explicit two-sided inverse `N` (`VN`, `NV`; interpolation from `Polynomial.UnitNodeInterpolation`, injectivity from `Polynomial.UnitNodeVanishing`), over any commutative ring. `grid-iso`: the n-fold tensor evaluation at the grid aⁿ is inverted by the n-fold coefficient map (`Arithmetic.TensorInterpolation`). |
| `Arithmetic.HermiteMatrix` | The Hermite jet matrix `J (i,j) k = coeff (taylor aᵢ Xᵏ) j` on s unit-separated nodes with common multiplicity r has an explicit two-sided inverse `N` (`JN` from `HermiteInterpolation.hermite-jobs`, `J-inj` from `Polynomial.JetVanishing.zero-of-jets`, `NJ` from `SquareInverse.right⇒left`); `grid-iso` gives the n-fold tensor map. r = 1 is `VandermondeInverse`. |
| `Arithmetic.MixedRadixJets` | Jet matrix `Φ` of the mixed-radix basis `G^u X^v` at unit-separated nodes with multiplicity r: block lower-triangular for the order/power level (`triangular`), diagonal blocks are unit-scaled Vandermonde matrices (`diag-injective`); hence vanishing jets of order below N force the coefficients of power below N to vanish, in one variable (`jets-injective-below`) and two variables for total order (`bivariate-injective-below`, via `LinearAlgebra.LevelTriangularTensor`), and in any number k of variables for total order (`jets-power-injective-below`, via the Kronecker power `LinearAlgebra.LevelTriangularPower.power-injective-below`). Footprint-injectivity step of the multiplicity-code rank formula. |
| `Arithmetic.MultiplicityPairing` | Multivariate form of Theorem 5.6 (orthogonality half) of Camps Moreno et al. (doi:10.1007/s10623-026-01812-2): the one-variable Hankel matrix H e e′ = Λ(X^{e+e′}) factors as Jᵀ·(M·J) through the jets of monomials and the block-diagonal Leibniz weights M (`pairing-factor`, using `Polynomial.AntiDiagonalSum.anti-diagonal`); `LinearAlgebra.TensorPairing` gives Kronecker powers and vanishing thresholds, hence `box-orthogonality`: for n variables, f of total degree < k and g of total degree ≤ n(D−1) − k, the jets of f are orthogonal to the M^{⊗n}-transformed jets of g. |
| `Arithmetic.WireRewrite` | `Rewrite` certificate (`lhs ≈ Σ branches`) and `substitute`: a checked base identity survives contraction with arbitrary client factors. Existence of base identities is not assumed. |
| `Arithmetic.EqualitySelector` | Coefficient extraction at unit-separated nodes (`extraction` from `VandermondeInverse.NV`), `filter-powers`, `selected`, `none`, the degree gap (`gap-above`, `gap-below`) and the quadratic equality selector (`quadratic-match`, `quadratic-mismatch`): at every exponent i ≤ 2MD + M² the extracted coefficient is q_D·[i = 2MD + M²] if τ = h and 0 otherwise. Ring-level counterpart of Alpöge, `Notes/EqualitySelector/QuadraticFilter.lean`. |
| `Arithmetic.HankelAntiTriangular`; agda-linear-algebra `LinearAlgebra.{LevelTriangularPower, PowerFootprint, TensorPairing, TensorDuality, PairingData, DataDuality}` | Supporting layers of the box duality: reversed Hankel matrix K = H·R unit lower-triangular with right inverse (`K-diagonal`, `KG`); Kronecker powers of level-triangular matrices (`power-injective-below`); `TensorDuality.power-dual` (n copies of one variable) and `DataDuality.data-dual` (heterogeneous products `⨂` of `PairingData.Data`, one grid and multiplicity per variable). |
| `Arithmetic.MultiplicityBoxDuality` | Theorem 5.6 of Camps Moreno et al., box jets, n variables, one node set per variable, over a commutative ring with unit-separated nodes: `box-orthogonality` (⊆) and `box-dual` (⊇, constructive: a functional on jets vanishing on all monomials of total degree < k is M^{⊗n}·jet(u) with u supported on total degree ≤ n·m − k, m = s·r − 1). The converse is proved by solving, via `LinearAlgebra.TensorDuality.power-dual` and the unit lower-triangular reversed Hankel matrix of `Arithmetic.HankelAntiTriangular`, not by a dimension count. |
| `Arithmetic.MultiplicityFootprint` | Footprint injectivity (`footprint-injective`): over any commutative ring, a bivariate polynomial of total degree < k ≤ s·N whose Hasse jets of total order < N vanish at all pairs of s unit-separated nodes (multiplicity r) is zero. Proof: expand monomials in the monic basis `G^u X^v` (`Polynomial.MonomialExpansion`), reduce to `MixedRadixJets.bivariate-injective-below`, return by `Polynomial.BoundedSum.bipush`. Exact rank for any k, N (two variables): `jets-footprint` (jets are a combination of the footprint columns), `footprint-column` (each footprint column is the jet vector of a polynomial of degree < k), `footprint-independent` (the columns are independent); so the image is free on the footprint { deg κ₁ + deg κ₂ < k, level κ₁ + level κ₂ < N }. Any number k of variables: `footprint-injective-power` (total degree < K ≤ s·N and vanishing jets of total order < N force v = 0), from the matrix lemma `LinearAlgebra.PowerFootprint.power-footprint-injective` applied to the factorisation J = Φ·U of monomial jets through basis jets (`J-factors`, `Ui-U`). |
| `Arithmetic.MultiplicityCodeInjectivity` | Example 5.1 of Camps Moreno et al. over F₂ from the general theorem: for k ≤ 4 the code map on polynomials of degree < k is injective, so the dimension is the monomial count 0, 1, 3, 6, 10 (`injective-below-4`, `counts`). For k = 5, twelve explicit Hermite indicators of degree < 5 (tables from Gauss elimination, checked by evaluation: `hermite-indicator`) give dimension 12. |
| `Arithmetic.MultiplicityOrthogonality`, `Arithmetic.HermiteTop` | Theorem 5.6 of Camps Moreno et al., orthogonality half, one variable: for deg f < k and deg g < D − k, the jets of f are orthogonal to the Leibniz pairing Σ λ_a(n) Σ_{i≤n} jet^i f · jet^{n−i} g (`orthogonal`, `duality-orthogonal`). The weights λ are the top row of the Hermite inverse N (`top-functional`; ≡-rings). Converse (`HermiteTop.dual-representation`, from `Polynomial.DualFunctional.dual-representation` and `Polynomial.AntiTriangularSolve`): a vector orthogonal to all jets of degree < k is the top-coefficient pairing with some g of degree < d − k, so the one-variable dual is exactly that family. The m-variable case and Theorems 5.10, 5.13 are not proved. |
| `Arithmetic.MultilinearVandermonde` | `V≋Z`, `N≋M`: the multilinear matrices `Z = [[1,0],[1,1]]`, `M = [[1,0],[−1,1]]` are the Vandermonde matrix and its interpolation inverse at the nodes {0, 1}; the multilinear transforms are the two-node, multiplicity-one case of `grid-iso`. |

## Assumptions and scope

- Integer results hold for every base `p ≥ 2` except `SmithValuation`, which needs `p` prime. They are not theorems about general discrete valuation rings.
- `SmithBudget` bounds the `p`-part of `det A`; it does not give `det A ∣ p^(Σδⱼ)`.
- Not proved: a concrete polynomial instance of the graded determinant bound (the statement is generic), unique-minimum equality and cancellation criteria, and the determinant identity for symmetric powers over arbitrary commutative rings (proved over ℤ). Filtration opposition (`Lattice.Opposition`) and signed duality (`Presentation.SignedDuality`) are proved; see the textbook.

## Sources

On the migration branches `Integer.Smith`, `Matrix.Determinant` and `Counting`/`Matrix` come from agda-linear-algebra and agda-probability, `NumberTheory.Valuation` from agda-number-theory, and `Polynomial.ListRing`, `ListTaylor`, `ListTruncated` from agda-polynomial-algebra; agda-math is not needed. Source theorems for each result are cited in the module headers and in the textbook section for that result.

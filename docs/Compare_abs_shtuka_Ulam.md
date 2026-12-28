# Arithmetic Shtukas over Spec ℤ vs.

* [Shtukas over Spec(Z): Definition, Calculus and use](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf) - Ulam.AI

Items whose exact statement, hypothesis shape, or infrastructure availability must be confirmed in source are tagged **[SI]**. PDF (ULAM.AI, 15 December 2026) Theorems 11.4, 11.5, 11.7 are explicitly *reported from an external Lean source* and are treated here as unverified external claims, exactly as the paper treats them.

**Important framing note on the request's §3 topic list.** Several requested topics — *clock curves, Novikov/Hahn series, Mazur's inequality, Tate weights, resonance primes, cyclotomic ultrametric monoids* — **do not occur in the attached paper**. They belong to the function-field / p-adic-Hodge shtuka literature, not to this paper. §4.7 below maps each requested topic to (i) the nearest actual content of the paper, (ii) the nearest ATG result, and (iii) whether a finite algebraic formulation exists. We do not attribute absent results to the paper.

---

## 1. Executive summary

1. **The paper's finite algebraic core is largely already in ATG, often in stronger form.** The tripod obstruction, three-subspace defect homology, arrangement complexes with explicit homotopies, Künneth, Frobenius descent and leg bounds, saturation/index calculus, Smith normal form arithmetic, and the Birkhoff valuation identity are all reported formalized, frequently over arbitrary commutative rings or abelian groups rather than the paper's fields.
2. **The paper's genuinely missing content is concentrated in four layers:** (a) real-valued ranks, Gaussian laws, and metric completeness (§2, §3, §5, §7); (b) abstract abelian/stable/∞-categorical machinery (§8 categories 𝒜_I, §9 rigidity no-gos, §10 universal rigid enlargement); (c) analytic number theory (Landau's lemma, Dirichlet series, Lefschetz trace formula, §11); (d) the unverified external inputs (Comp), (Deg), Pos.
3. **Much of layer (a) is finitely reducible.** The central numerical obstruction of Theorem 3.1(d) is a 4×4 rational matrix computation (value −¼ log 2); all tripod moments are rational multiples of log 2 because the relevant block sizes are powers of 2. The slope inequality (P2) and Theorem 11.8 (abc threshold deduction) admit *exponentiated* ℕ/ℚ formulations with no logarithms and no ℝ. These are flagship reconstruction targets.
4. **ATG already contains a finite obstruction that is sharper than the paper's limiting argument** for the F₂-line tripod: `LinearAlgebra.ThreeFlagCounterexample` certifies the inclusion–exclusion cell 2 − 3 = −1 by `refl`. No Gaussian limit is needed to rule out a simultaneous probability model for that configuration.
5. **Two existing ATG modules are direct shtuka hooks:** `Arithmetic.ShtukaBudget` (δ_p(vu,S) ≤ δ_p(v,uS) + δ_p(u,S)) and `Arithmetic.EqualitySelector` (explicitly the ring-level counterpart of the Alpöge Lean `EqualitySelector` cited by the paper's source chain).
6. **Internal inconsistencies in the index** (SymmetricPower determinant scope; MultiplicityOrthogonality vs. MultiplicityBoxDuality scope; truncated rows) must be resolved by source inspection before roadmap planning (§6.2).
7. **Honesty constraint on the arithmetic applications:** Pos(L,δ) for all δ < ½ is *equіvalent* tо RH for ζ_L (paper, after Cor. 11.3). Formalizing the conditional deductions certifies bookkeeping, not progress toward RH/abc. The abc constants are triple-exponential and practically vacuous; their value is formal, not computational.
8. **Recommended strategy:** do not build abstract abelian categories first. Extend the existing Freyd-presentation / Smith-certificate / ℕ-valuation pattern: rational p-lattices, exponentiated polarisation, exceptional-prime certificates, finite Frobenius/reciprocity examples, and the exponentiated abc-threshold lemma.

Coverage legend: **C** = complete (reported, at the stated generality); **P** = partial (core present, packaging or generality missing); **M** = missing; **A** = requires additional assumptions/infrastructure; **[SI]** = source inspection needed. "C-fin" = the *finite shadow* of the paper statement is complete or immediately implementable; the paper's analytic statement itself is not claimed covered.

---

## 2. Systematic comparison, section by section

### 2.1 Paper §2 — Ranked categories, filtrations, ultrametrics, Gaussian axioms

| Paper item | Agda Counterpart | Coverage | Notes |
|---|---|---|---|
| Def. 2.1 ranked category (abelian cat., generator W, faithful additive ℝ-rank) | [`Presentation.Subspace`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/Subspace.agda), [`Presentation.Join`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/Join.agda), [`Presentation.JoinDimension`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/JoinDimension.agda); [`LinearAlgebra.RankSubspace`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankSubspace.agda), [`LinearAlgebra.RowBasis`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RowBasis.agda); [`Lattice.NormalisedTable`](../src/Lattice/NormalisedTable.agda) (ℕ→ℚ) | P / A | Subobject lattices with rank exist over 𝔽_q and ℤ (Freyd). Abstract abelian categories and ℝ-ranks are absent. ℚ-normalisation exists; ℝ does not. |
| rel(A,B) identities: rel(A,C)=rel(A,B)+rel(B,C); rel(u\*A+B,B)=rel(A,u\*B) | [`LinearAlgebra.RankRelative.rel-triangle`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankRelative.agda), `rel-zero`; [`Lattice.Valued`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/Valued.agda), [`Lattice.ModularLaw`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/ModularLaw.agda); [`Lattice.Interval`](../src/Lattice/Interval.agda) (second isomorphism); [`Freyd.SecondIsomorphism`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/SecondIsomorphism.agda) (A/(A∩B) ≅ (A+B)/B, ℤ example 2ℤ,3ℤ) | C (finite scale) | The isomorphism underlying the rel identity is formalized over commutative rings with weak kernels, incl. ℤ (`Integer.WeakKernel`). ℝ-scale is terminology, not math. |
| Lemma 2.2 (completeness ⇒ complete lattices, sup/inf preservation) | [`Lattice.FiniteSub`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/FiniteSub.agda), [`Lattice.GeneratedEnumeration`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/GeneratedEnumeration.agda), [`Lattice.JoinIrreducible`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/JoinIrreducible.agda) | C-fin / M | Finite lattices are trivially complete. ℝ-indexed completeness is outside constructive scope; replace by finite/rational chains (§3.1). |
| Lemma 2.4 (joint law of *two* filtrations from modular valuation; uniqueness; d metric) | [`Lattice.JointGrade`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/JointGrade.agda) (D2 = ‖·‖²ʳ+‖·‖²ᶜ−2·pair); [`Lattice.NormalisedTable`](../src/Lattice/NormalisedTable.agda); [`Lattice.BirkhoffValuation`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/BirkhoffValuation.agda) | P | Joint-grade bookkeeping and the valuation→measure extension on a *finite distributive* lattice are formalized. Probability measures on ℝ² are not. The "no joint law for ≥3" phenomenon is certified finitely by `LinearAlgebra.ThreeFlagCounterexample` (see §2.2). |
| Midpoints, NPC inequality, ⊞ | [`HN.Objective`](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/Objective.agda) (J(F)−J(H) = D2+2(pair−ID) ≥ D2), [`Lattice.Opposition`](../src/Lattice/Opposition.agda), [`Lattice.Splitting`](../src/Lattice/Splitting.agda) | M (related, **not equivalent**) | ATG's quadratic-defect/objective-gap calculus is a discrete analogue of the paper's pairing geometry. **Do not identify HN flags with NPC midpoints**: different definitions, different theorems. |
| Ultrametric data, partitions P_t, entropy norm, powers, products, stabilisation | [`Algebra.UltrametricPartition`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/UltrametricPartition.agda) (equivalence, nested, relabel, scale, max-product, **from-partitions**), [`Algebra.RationalUltrametric`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/RationalUltrametric.agda) | P | The partition↔ultrametric correspondence, including *reconstruction of the ultrametric from nested equivalences*, is formalized (ℕ and ℚ). Entropy/norm formulas with logs are not; for 2-power block sizes they are rational after factoring log 2 (proposed T1). |
| Def. 2.5 Gaussian structure (G1)–(G5) | — | M | Transcendental laws. Finite shadows: tripod Gram obstruction (T1), group-algebra tripod (T1b), `LinearAlgebra.KroneckerRank` + `Presentation.TensorIntersection` for the product/independence structure. Existence is open even classically (paper Problem 12.1). |

**More general in ATG:** `Lattice.BirkhoffValuation` is a standalone machine-checked theorem for finite distributive lattices with strict modular valuations (peeling maximal join-irreducibles); the paper utilizes the same fact as a cited measure-extension step (after Cor. 3.3 and inside Thm. 8.3). `Algebra.UltrametricPartition.from-partitions` reconstructs valuations from partition data constructively; the paper cites [I, Prop. 16.3] for the analogous correspondence.

### 2.2 Paper §3 — The tripod (Theorem A)

| Paper item | Agda Counterpart | Coverage | Notes |
|---|---|---|---|
| Thm. 3.1(a) moments ∥Y_i∥²=log 2, ∥M∥²=½log 2, ⟨Y_i,M⟩=½log 2 | [`Algebra.UltrametricPartition`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/UltrametricPartition.agda), [`Lattice.NormalisedTable`](../src/Lattice/NormalisedTable.agda) (ingredients) | P → C-fin proposed | All entropies of partitions of {0,1}² are in {0, log 2, 2 log 2}. Factoring log 2, the entire moment computation is ℚ-arithmetic on a 4-element set (T1). Verified by hand: jumps of h at t=0,1 give ∥y_i∥²=log 2; ∥u_J∥²=2 log 2; ⟨y_i,u_J⟩=log 2. |
| Thm. 3.1(b) common midpoint Y_i⊞Y_j = F(u_J) | — | M | Metric statement. The *lattice* shadow (three partitions of the square, any two with common join, permuted by Sym₄) is refl-checkable (T1b). |
| Thm. 3.1(c) pairwise independence | [`Lattice.Independence`](../src/Lattice/Independence.agda) (meet-zero independence); [`LinearAlgebra.KroneckerRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/KroneckerRank.agda), [`Presentation.TensorIntersection`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/TensorIntersection.agda) (product ranks) | P | **Caution:** `Lattice.Independence` is val(X∧Y)=0 ⇒ additivity — *not* product-law independence. The paper's independence is ℓ(Y_i^a∩Y_j^b)=ℓ(Y_i^a)ℓ(Y_j^b); its finite linear-algebra analogue is Kronecker rank multiplicativity, which is formalized. The Gaussian-law statement is not. |
| Thm. 3.1(d) Gram matrix not PSD; value −¼ log 2 on (½,½,½,−1) | — (proposed T1) | C-fin proposed | Pure ℚ computation: G (units of log 2) = diag-block with G_ii=(1,1,1,½), G_{i4}=½, G_{ij}=0; Gv=(0,0,0,¼); vᵀGv=−¼. Verified by hand. The probabilistic corollary ("no four random variables") needs a PSD-Gram lemma for finite families of square-integrable variables — a foundational probability task, not analysis. |
| Cor. 3.2 (Boolean Sub(W) ⇒ no Gaussian structure) | [`LinearAlgebra.ThreeFlagCounterexample`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ThreeFlagCounterexample.agda), [`Presentation.NonDistributiveF2`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/NonDistributiveF2.agda), [`Lattice.DistributivityDecision`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/DistributivityDecision.agda) | C-fin (different configuration) | ATG certifies the obstruction for the **F₂-line tripod** exactly (cell −1). The paper's Gaussian tripod has *product* pairwise joints, so its obstruction is the 4-variable Gram fact, not the meet-zero cell. Both are finite; they are **not the same configuration** (the paper itself calls the F₂ lines an "analogue"). |
| Cor. 3.3 (rigid + invertible W ⇒ no Gaussian structure) | — | M | Uses Sub(1) Boolean via idempotents of End(1) [DM 1.17]. A small commutative-ring idempotent lemma would give the finite core; the categorical packaging is missing. |
| Prop. 3.4 (measurable planes realise the tripod) | — (proposed T5 for the mixture mechanism) | M / P-fin | Real Gaussians α,β are transcendental. The *two-point mixture* mechanism (invariance without stability) is finitely formalizable (T5). The midpoint inequality case analysis is finite linear algebra per point (≤2 steps in a plane) and could be done over ℚ at rational weights. |
| Prop. 3.5 (classical field Φ_I satisfies all but G4; norm formula; variance 2 log 2) | [`Algebra.UltrametricPartition`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/UltrametricPartition.agda), [`Arithmetic.LevelCount`](../src/Arithmetic/LevelCount.agda) (ingredients) | M / C-fin proposed | (a) is a finite sum over (ω,j) with weights log(j/(j−1)); (c) variance = log 2 + log(3/2) + log(4/3) = 2 log 2 — verified by hand; rational after factoring log 2 only for the *total*, not individual terms (log 3 appears). Treat (c) as a ℚ-linear combination of formal log-symbols, or skip. |

**Challenge to the paper (minor):** Thm. 8.3's "no measurable realisation" proof passes through distributivity, Birkhoff mass, nested grids, and a limit. For any *fixed finite* configuration the obstruction is already exact (negative inclusion–exclusion cell or non-PSD rational Gram matrix). ATG's `refl` certificates are stronger per unit of machinery. The limit argument is only needed to obstruct *all* measurable models uniformly; a constructive development should state the finite obstruction first and treat the uniform statement as a separate, optional analytic layer.

### 2.3 Paper §4 — Arithmetic categories, reduction, Frobenius (Theorem B(a,b), C(a–c))

| Paper item | Agda Counterpart | Coverage | Notes |
|---|---|---|---|
| Def. 4.1 (Z1)–(Z4) | [`Arithmetic.Saturation`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/Saturation.agda) (Z2 for matrices), [`Arithmetic.SmithImage`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithImage.agda)/[`Arithmetic.SmithFibre`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithFibre.agda) (Z3 counting), [`Arithmetic.SmithValuation`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithValuation.agda), [`Arithmetic.DeterminantBudget`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/DeterminantBudget.agda) (Z4 at ℤ-scale) | P / A | Concrete ℤ-model covered piecewise. Abstract category + generator axiom absent. **Hidden dependency:** "torsion" = killed by *one* integer; the Serre-quotient argument needs the generator axiom (Z1) to exclude ℚ/ℤ-type objects. A formalization must carry this. |
| Thm. 4.2(a) generic fibre, χ_p additivity, saturation right adjoint to j\* | [`Arithmetic.Saturation`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/Saturation.agda) (`saturate`, `Split.include`, `Split.recover`), [`Algebra.EulerCharacteristic`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/EulerCharacteristic.agda), [`Group.ExactIndex`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Group/ExactIndex.agda) | P | Concrete saturation is complete for ℤ-matrices. The adjunction packaging ("j\*X ⊆ j\*S ⇔ X ⊆ S") is a small order-theoretic addition (T17). Serre quotient as a category: M. |
| Thm. 4.2(b) S ∩ pⁱWⁿ = pⁱS; preimages/sums of saturated are saturated | [`Arithmetic.Saturation.Split`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/Saturation.agda), [`Freyd.RowIntersection`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/RowIntersection.agda) (ℤ weak kernel) | C (ℤ) [SI] | Confirm exact lemma names/shapes in `Saturation`. |
| Thm. 4.2(c) exact sequence 0→Q[p]→u\*S/pu\*S→red_p(u°\*S)→Q/pQ→0; ℓ_p(Q[p])=ℓ_p(Q/pQ) | [`Arithmetic.ScalarImage`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/ScalarImage.agda), [`Arithmetic.PrimePowerImage`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/PrimePowerImage.agda), [`Arithmetic.SmithImage`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithImage.agda), [`Arithmetic.SmithFibre`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithFibre.agda) (`image-times-fibre`), [`Arithmetic.SaturationDefect`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SaturationDefect.agda), [`Arithmetic.ModularCokernel`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/ModularCokernel.agda), [`Arithmetic.MatrixCorrection`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/MatrixCorrection.agda) | P (counting C-fin) | The *numerical* content — both sides p^{#{aᵢ≥1}} for Q=⊕ℤ/p^{aᵢ} — follows from the scalar image/fibre exponent formulas at k=1 (T9). The object-level exact sequence (snake lemma) is missing; index explicitly notes the identification Λ(uS)/uΛ(S) in `SaturationDefect` is *cited, not proved*. |
| Prop. 4.3 restricted product Λ(S) ≅ ∏′_p Λ_p(S) | [`Algebra.ComaximalCRT`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/ComaximalCRT.agda), [`Algebra.LinearCRT`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/LinearCRT.agda), [`Arithmetic.IntegerModRing`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/IntegerModRing.agda), [`Arithmetic.SmithFibre`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithFibre.agda) | M as theorem; C-fin proposed (T8) | For ℤ/n: subgroups ↔ tuples of subgroups of ℤ/p^{v_p(n)}; CRT idempotents explicit. Ingredients all present. |
| Thm. 4.4(a) descent C_p ≃ norm-one Frobenius objects; quasi-inverse ker(θ−1) | [`LinearAlgebra.TwistedTrace.trace-fixed`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/TwistedTrace.agda) (telescoping, no division by f — exactly the paper's T_c trick), [`LinearAlgebra.FrobeniusDescent`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescent.agda), [`LinearAlgebra.FrobeniusDescentExact`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescentExact.agda) (`certificate`, `fixed`, `reconstruct-vector`), [`LinearAlgebra.ReducedEchelon.Finite.leg-fixed`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ReducedEchelon/Finite.agda), `OrbitBasis.Periodic.ExactOrder` [SI] | C (vector descent over 𝔽_q) / P (categorical equivalence) | ATG uses σ^{f+1}=id where the paper uses θ^f=1 — off-by-one convention, not a mathematical difference. The µν=1/νµ=1 trace-dual computation is the content of `reconstruct-vector` + the exact-order certificate [SI for the full two-sided inverse at matrix level]. |
| Thm. 4.4(b) numerical invariance ℓ_q(t^{(p)}\*S)=ℓ_q(t\*S) for stable S | `LinearAlgebra.FrobeniusLeg.stable⇔leg-zero`, `LinearAlgebra.RankSubspace.factors⇒rank`, `RankPreimage` | C [SI assembly] | Stability criterion and rank-factorization are present; the displayed equality is a short assembly (θ rank-preserving automorphism + semilinearity). |
| Thm. 4.4(c) infinite-order twist does not descend, even after finite extension | — | M; C-fin proposed | Finite truncation: if a^{fr}≠1 then (a⊗1)Φ is not norm-one over 𝔽_{q^r} (conjugation preserves iterates). The infinite-dimensional shift example is out of finite scope. |
| Prop. 4.5 leg bound \| ℓ_q(t^{(p)}\*S)−ℓ_q(t\*S)\ | ≤ leg(S) | `LinearAlgebra.FrobeniusLeg.leg-bound`, `RankRelative.rel-triangle`, `RankPreimage.rel-kernel` | C | This is precisely the paper's "a leg bounds its failure". The converse equivalence over perfect fields (projector with kernel S) is `stable⇔leg-zero`. |
| Example 4.6 (invariance ⇏ stability, measurable ℤ-modules) | — (proposed T5) | M; C-fin proposed | **Finite shadow:** two-point product category Vect_{𝔽_q}×Vect_{𝔽_q} with averaged rank; S=(L,L′), L not over 𝔽_p, q=p². Then ΦS=(L′,L)≠S, S∩ΦS=0, leg=1, and image-rank invariance holds for all t. **Warning:** the naive direct-sum "shadow" S=L⊕L′ ⊆ 𝔽_q⁴ is Φ-*stable* and does **not** reproduce the phenomenon; the mixture (pair) structure is essential. |
| `FrobeniusCore` (largest σ-stable subspace) | [`LinearAlgebra.FrobeniusCore.core`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusCore.agda), `core-stable`, `core-inside`, `core-maximal` | C (ATG stronger) | The paper has no analogue of the *canonical leg-zero core*; this is extra ATG structure relevant to "moving legs" (§4.7). |

### 2.4 Paper §5 — Real exponents (Theorem B(c))

| Paper item | Agda Counterpart | Coverage | Notes |
|---|---|---|---|
| Def. 5.1 real p-lattices, π_t, rel/ind integrals | [`Lattice.ExponentVectors`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/ExponentVectors.agda), [`HN.Flag`](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/Flag.agda) (integer grades), [`HN.Series`](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/Series.agda), [`Arithmetic.Profile`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/Profile.agda), [`Arithmetic.Domination`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/Domination.agda) | M (ℝ); P (rational skeleton) | ℝ-indexed periodic chains are not constructive as stated. **Constructive alternative:** common-denominator N periodic chains of ℤ-lattices; π^{1/N} = one-step shift; rel/ind = finite sums / N. Flagship T11. |
| Thm. 5.2(a) lattice ops, rel properties, ι embedding | [`Arithmetic.MatrixCorrection`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/MatrixCorrection.agda) (`smith-law`, `length-law`, `ratio-correct`), [`Arithmetic.SaturationIndex`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SaturationIndex.agda) (`smith-order`, `index-invariant`), [`Lattice.Valued`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/Valued.agda) | P | Index calculus for ℤ-lattices is formalized; the periodic-chain packaging is missing. |
| Thm. 5.2(b),(c) flow group law; rel(A,π_tA)=nt; ind shift | [`HN.Threshold`](../src/HN/Threshold.agda), [`HN.ThresholdArith`](../src/HN/ThresholdArith.agda), [`HN.WeightedDegree`](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/WeightedDegree.agda) (related) | M; C-fin proposed | At rational scale these are finite-sum identities (T11). |
| Thm. 5.2(d) purity ι(S)∩π_t o_n = π_t ι(S); defect = I_p(u,S) | [`Arithmetic.Saturation.Split`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/Saturation.agda), `MatrixCorrection`, `ShtukaBudget` | C (ℤ core) [SI] | Purity is S∩pⁱℤⁿ=pⁱS. |
| Thm. 5.2(e) λ_p(y), ind = mean of y | [`HN.Flag`](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/Flag.agda), [`HN.Slope`](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/Slope.agda), [`Lattice.NormalisedTable`](../src/Lattice/NormalisedTable.agda) | P; C-fin proposed | Integer-grade flags exist; rational weights via scaling. |
| Thm. 5.2(f) Goldman–Iwahori: real p-lattices ↔ ultrametric norms on ℚ_pⁿ | [`Algebra.UltrametricPartition.from-partitions`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/UltrametricPartition.agda), `RationalUltrametric`, [`Arithmetic.DiagonalCriterion`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/DiagonalCriterion.agda), [`Arithmetic.SmithResidue`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithResidue.agda) | M (general); P (finite shadow) | Diagonal norms ↔ exponent vectors modulo permutation is `DiagonalCriterion` + Smith. The full building bijection needs p-adic norms (missing). |
| (T3),(T8),(T9) completeness; λ_p extension to all filtrations | — | M (**paper also incomplete**, Remark 7.5) | Not a gap *relative to the paper*. Constructive stance: rational chains suffice for every finite theorem; completion is optional research (Hahn/Novikov not needed — §4.7). |
| Containment of diagonal p-lattices up to GL_n(ℤ) | [`Arithmetic.DiagonalNecessity`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/DiagonalNecessity.agda), [`Arithmetic.DiagonalSufficiency`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/DiagonalSufficiency.agda), [`Arithmetic.DiagonalCriterion`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/DiagonalCriterion.agda), [`Arithmetic.DiagonalRestriction`](../src/Arithmetic/DiagonalRestriction.agda), [`Arithmetic.DiagonalTensor`](../src/Arithmetic/DiagonalTensor.agda), [`Arithmetic.Profile`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/Profile.agda), [`Arithmetic.Hall`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/Hall.agda), [`Arithmetic.HallGeneral`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/HallGeneral.agda), [`Arithmetic.Positions`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/Positions.agda), [`Arithmetic.MatchingInjection`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/MatchingInjection.agda) | C (ATG stronger) | cum a_s k ≤ cum S k ∀k ⇔ restriction, with explicit L,R and copy-cost form, for diagonal tensors of every order ≥ 2. This is the dominance-order combinatorics underlying relative positions of lattices — the *combinatorial core of Mazur-type inequalities* (see §4.7 for the precise, non-overclaiming connection). |

### 2.5 Paper §6 — Base change and reciprocity (Theorem C(d))

| Paper item | Agda Counterpart | Coverage | Notes |
|---|---|---|---|
| Def. 6.1 C_O, regular representation, σ\* | [`Matrix.SquareRing`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/SquareRing.agda), [`Matrix.KroneckerRing`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/KroneckerRing.agda), [`Algebra.EndomorphismRing`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/EndomorphismRing.agda); ℤ[i] constructible via [`Reduction.UnivariateIdeal`](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Reduction/UnivariateIdeal.agda) (X²+1) and [`Reduction.AllVariables`](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Reduction/AllVariables.agda) (tensor products of quotients) | M (abstract); C-fin proposed (T6) | The reduction library gives R[X]/(monic) over any commutative ring — quadratic integer rings and their tensor squares are *already constructible* from existing machinery. |
| Thm. 6.2(a),(b) O-linear abelian, adjunction, Γ-action | — | M | Categorical. Matrix-level regular representation is routine. |
| Thm. 6.2(c) reciprocity R_P∘σ\* = σ̄\*∘R_P | — (proposed T6) | M; C-fin proposed | ℤ[i], p=5=(2+i)(2−i): residues carry i≡3 mod (2+i), i≡2 mod (2−i); conjugation swaps them. refl-checkable via `IntegerModRing` + `Reduction`. |
| Thm. 6.2(d) R_P(σS)=Φ(R_P S) at Frobenius σ | [`LinearAlgebra.FrobeniusLeg`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusLeg.agda), [`LinearAlgebra.FrobeniusCore`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusCore.agda) (ingredients) | P | Finite instance assembleable from T6 + Frobenius twist lemmas. |
| Thm. 6.2(e) len_p(S/aS)=Σ_{P\| p} v_P(a) f_P rk_P S | `Arithmetic.SmithDeterminant`, `SmithValuation`, `DeterminantRowPower`, `SmithBudget` | P (free case C-fin) | For S free over ℤ: det(mult by a) = N(a)^r, v_p = Σv_p(dᵢ). General saturated/projective case needs Dedekind ideal factorization (missing; the paper's proof chooses π,ρ with Pⁱ=πO+Pⁱ⁺¹ — classically fine, constructively needs ideal certificates). |
| Def. 6.3 regularity; Example 6.5 (ℤ[i], α_p≠½) | — (proposed T6) | M; C-fin proposed | The *residue computation* is finite; the weighted-rank non-constancy is a ℚ-check once residues are computed. |
| Cor. 6.4 Frobenius-class detection by residues | — (proposed T15) | M; C-fin proposed | Orbit/cycle counting; see Cor. 10.8 below. |
| Galois descent away from discriminant (Barr–Beck comonadicity) | — | M | Higher-categorical; finite cocycle check for ℤ[i]/ℤ possible. |

### 2.6 Paper §7 — Polarisations and shtukas

| Paper item | Agda Counterpart | Coverage | Notes |
|---|---|---|---|
| (P1) deg S ≤ 0, additivity | [`Arithmetic.SmithDeterminant`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithDeterminant.agda) (det = ±∏dᵢ), [`Matrix.IntegerHadamard`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/IntegerHadamard.agda) | C-fin (exponentiated) | deg S = −log covol ≤ 0 ⇔ Gram det ≥ 1 — trivial for positive integer Gram determinants. Keep deg as the *integer* Gram determinant; no logs. |
| (P2) slope inequality with archimedean term log‖g‖_∞ + Σlog(1+ν_k) | [`Arithmetic.SmithHadamard`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithHadamard.agda), [`Algebra.AMGM`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Algebra/AMGM.agda), [`Algebra.SelectedSum`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/SelectedSum.agda), `SmithAMGM`, [`Arithmetic.AdelicComparison`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/AdelicComparison.agda), `LocalMean`, [`Arithmetic.SmithPivotValuation`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithPivotValuation.agda), [`Arithmetic.ExteriorSquare`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/ExteriorSquare.agda) (2×2 Cauchy–Binet), [`Tensor.RectangularDeterminant`](../src/Tensor/RectangularDeterminant.agda) (vanishing case) | P; C-fin proposed (T13) | The paper's proof is Cauchy–Binet + Hadamard + ∏(1+ν_k) expansion. ATG has Hadamard, AM–GM, and an adelic comparison "with both sides raised to the power 2q" — **the exponentiated form of exactly this kind of inequality** [SI: compare constants and hypotheses with (P2) before claiming overlap]. Missing: general Cauchy–Binet (T12) and product expansion (T2). Exponentiated target: N(g,S)²·Δ(g°S) ≤ ‖g‖_∞^{2r}·∏_k(1+ν_k)·Δ(S), all ℕ. |
| (P3) projection inequality | [`Presentation.GradedRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/GradedRank.agda), [`Presentation.GradedDimension`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/GradedDimension.agda), [`Presentation.BlockRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/BlockRank.agda), [`Presentation.RelativeDimension`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/RelativeDimension.agda), [`Presentation.ComplementBlock`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/ComplementBlock.agda) | P | Linear-algebra shadow present; metric step needs Hadamard on projected Gram. |
| Prop. 7.2 (ℤ with covolume degree is polarised) | as above | P → C-fin via T13 | |
| Def. 7.3 shtuka (S1)–(S5); Thm. 7.4 shadow | [`Arithmetic.ShtukaBudget`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/ShtukaBudget.agda), [`Arithmetic.EqualitySelector`](../src/Arithmetic/EqualitySelector.agda) (hooks) | M (existence open — paper Problem 12.2) | (S2) independence = `KroneckerRank`/`TensorIntersection` at finite scale; (S5) entropy bound transcendental, binomial shadow C(2n,n) ≤ 4ⁿ (T7). |
| Prop. 7.7 flow vs. Frobenius (both identity on steps; no symmetry realises ξ≠1) | [`LinearAlgebra.FrobeniusLeg`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusLeg.agda), [`HN.Flag`](https://github.com/verify-right/agda-module-theory/blob/develop/src/HN/Flag.agda) (reindexing) | C-fin proposed (fold into T11) | (b) is variance comparison — trivial at rational scale. |
| Chebyshev shadow §11: Σ_{n<p≤2n} log p ≤ log C(2n,n) ≤ 2n log 2 | [`Arithmetic.LevelCount`](../src/Arithmetic/LevelCount.agda) (binomials) | C-fin proposed (T7) | ∏_{n<p≤2n} p ∣ C(2n,n) and C(2n,n) ≤ 4ⁿ in ℕ. Needs factorial divisibility + decidable primality (agda-number-theory [SI]). |

### 2.7 Paper §8 — Tensor on disjoint supports, arrangement cohomology (Theorem E)

| Paper item | Agda Counterpart | Coverage | Notes |
|---|---|---|---|
| Categories 𝒜_I of constructible subquotients; "abelian with faithful exact functor" | [`Freyd.Presentation`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Presentation.agda), [`Freyd.Cokernel`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Cokernel.agda), [`Freyd.Kernel`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Kernel.agda), [`Freyd.RingBridge`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/RingBridge.agda), [`Freyd.FieldKernel`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/FieldKernel.agda), [`Integer.WeakKernel`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Integer/WeakKernel.agda), [`Freyd.Homology`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Homology.agda) | P / A | The Freyd-presentation machinery is the constructive replacement. **Index explicitly: "Theorem 6.3 is not formalized"** (Posur) — the abelian-ness theorem is the key foundational gap for this layer. |
| Thm. 8.1 biexact ⊠, ranks multiply, unit V | [`Presentation.TensorIntersection`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/TensorIntersection.agda) (`Constrained`, `embed`, `coefficients`, `existence`, `uniqueness`), [`LinearAlgebra.KroneckerRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/KroneckerRank.agda), [`Presentation.ProductArrangementChains`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/ProductArrangementChains.agda) (`chain-values`, `values-admissible`) | C (concrete linear algebra) / P (categorical biexactness) | ⊠ on subobjects = matrices with columns in S, rows in S′ = exactly `Constrained C` (R C = 0, C Sᵀ = 0). Rank multiplicativity = `kronecker-rank`. |
| Arrangement complex, H⁰ = X/ΣAᵢ, Euler characteristic = inclusion–exclusion | [`Algebra.DeletionComplex`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/DeletionComplex.agda) (`square-zero`, `supported`, `bottom`, `hit`, `singletons-within`), [`Algebra.EulerCharacteristic`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/EulerCharacteristic.agda), [`Presentation.DeletionMatrix`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/DeletionMatrix.agda) (`apply-∂`, `apply-apply`), [`Presentation.ArrangementComplex`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/ArrangementComplex.agda), [`Presentation.ArrangementConstraints`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/ArrangementConstraints.agda), [`Presentation.ArrangementFreyd`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/ArrangementFreyd.agda) | C (ATG stronger) | Any abelian coefficient group; explicit incidence matrices; D² = 0 entrywise; constraint matrices preserving arrangement chains. |
| Prop. 8.2 external Künneth | [`Algebra.FieldKunneth`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/FieldKunneth.agda) (graded, dims multiply, Weibel 3.6.3), [`Algebra.KunnethCore`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/KunnethCore.agda) (any commutative ring), [`Algebra.Char2Kunneth`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/Char2Kunneth.agda), [`Algebra.TensorContraction`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/TensorContraction.agda), [`Presentation.ProductSubsets`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Presentation/ProductSubsets.agda) (`differential` d_A⊗1+σ_A⊗d_B, chain isomorphism), [`Presentation.ProductArrangementChains`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Presentation/ProductArrangementChains.agda) | C (discrete fields / commutative rings) | The paper's B⋄E arrangement is exactly the product arrangement; ATG's chain isomorphism + Künneth contraction give the formula constructively, with explicit homotopies. |
| Thm. 8.3 D = H⁻¹(A,B,C) ≠ 0; D^{⊕2ʳ}; no measurable realisation | [`Algebra.ThreeSubspaceHomology`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/ThreeSubspaceHomology.agda) (`boundary⇔`, H⁻¹ ≅ D), [`LinearAlgebra.ThreeSubspaceDefect`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ThreeSubspaceDefect.agda) (`defectPresentation`, `defect-presentation-dimension`, `corrected-inclusion-exclusion`), [`LinearAlgebra.ThreeLinesF2`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ThreeLinesF2.agda) (defect dim 1), [`Algebra.FourPlaneHomology`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/FourPlaneHomology.agda) ((0,0,1)), [`Algebra.ProductGrading`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/ProductGrading.agda) (`product-dimension`), [`Algebra.FieldKunneth`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/FieldKunneth.agda) | C (defect + iterates, finite scale); M (uniform measurable no-go) | The finite obstruction is `ThreeFlagCounterexample` (−1 cell) + `BirkhoffValuation` contrapositive + `DistributivityDecision`. The binomial-tail limit is the only analytic ingredient (T17-lemma). |
| Prop. 8.4 integral comparison; 0→H^a(K)/p→H^a(K/p)→H^{a+1}(K)[p]→0; finitely many exceptional primes | [`Integer.BaseChangeExample`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Integer/BaseChangeExample.agda) ([[1,0],[1,2]]: Smith diag(1,2) over ℤ, rank 1 over 𝔽₂ — the paper's (1,0),(1,p) example), [`Lattice.IntersectionDefect`](../src/Lattice/IntersectionDefect.agda), [`Arithmetic.BaseChangeIntrinsic`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/BaseChangeIntrinsic.agda), [`Arithmetic.SmithMinor`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithMinor.agda), [`Arithmetic.RationalRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalRank.agda) | P; C-fin proposed (T4) | Exceptional-prime finiteness: primes where reduced rank drops divide an explicit nonzero minor (T4). Universal-coefficient exact sequences: object-level M, counting P via `SmithFibre`. |
| Local indices as H⁰ lengths of [S→T] | [`Arithmetic.SaturationDefect`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SaturationDefect.agda) (`length-additive`, `residue-subadditive`, `truncated-subadditive`), [`Arithmetic.ModularCokernel`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/ModularCokernel.agda), [`Arithmetic.MatrixCorrection`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/MatrixCorrection.agda), [`Freyd.Homology.CyclesAndBoundaries`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Homology.agda) | P | Index explicitly notes the Λ(uS)/uΛ(S) identification is cited, not proved — a genuine gap matching the paper's snake-lemma layer. |

### 2.8 Paper §9 — Rigidity obstructions (Theorem F(a,b))

| Paper item | ATG coverage | Coverage |
|---|---|---|
| Thm. 9.1 (no biexact unital tensor integrally; exact functors to rigid kill torsion) | — | M. Short formal proof, but needs abelian+tensor category infrastructure. Low arithmetic payoff; defer or do in a foundations category library. The *phenomenon* (p injective on ℤ, zero on ℤ/p) is the content of `Presentation.Fibre`'s characteristic-p note. |
| Lemma 9.2 (multiplicity bound ℓ(1) ≤ d Σ_{mᵢ<b} mᵢℓ(Xᵢ) + b⁻²ℓ(V⊗V∨)) | — | M. Proof checked by hand (coevaluation retractions, diagonal retention); the analytic input is a binomial tail bound (T17-lemma, ℚ). |
| Thm. 9.3 (no rigid tensor on Gaussian fibre with independence) | finite instances via §2.7 rows | M (theorem); C-fin (obstruction instances). |
| Prop. 9.4 (shtuka morphisms monic; contravariant functors identify parallel maps) | — | M. Elementary split-mono/split-epi argument; needs a category of shtukas, which ATG does not have and should not build yet. |

### 2.9 Paper §10 — Rigid derived coefficients (Theorem F(c,d))

| Paper item | ATG coverage | Coverage |
|---|---|---|
| Thm. 10.1 oriented-Brauer dg category R₀; fully faithful i; End(1)=ℤ; trace zero on single letters | [`Algebra.NoncommutativeSolver`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/NoncommutativeSolver.agda), [`Algebra.EndomorphismRing`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Algebra/EndomorphismRing.agda), [`Matrix.SquareRing`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/SquareRing.agda), [`Matrix.KroneckerRing`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/KroneckerRing.agda), [`Finite.SumRing`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Finite/SumRing.agda) (ingredients) | M (dg/∞); C-fin proposed (T10/T20) | The *combinatorial* content — words, matchings, glue-and-kill-loops, unique matching M₊→N₊, trace closes a loop hence zero — is finite and refl-checkable over ℤ for finite label sets. The dg/Perf/Day-convolution layer is out of constructive reach. |
| Thm. 10.2 universal UC, mapping property Fun⊗(UC,T) ≃ Fun^ex(D,T)×Coh(T) | — | M. Stable ∞-categories, free commutative algebras, bordism pushout for duals, Verdier quotients. Genuine foundational gap; research-level in HoTT. |
| Cor. 10.3 SH(S) → Ind(UC) | — | M. |
| Prop. 10.4 Betti/étale realisations; Cor. 10.5 enlargement necessary | — | M. Classical external inputs (finitude, proper base change, Artin comparison). |
| Thm. 10.6 pullback category G_{S₀} with Frobenius | — | M. |
| Prop. 10.7 point counts from kernel ranks | [`LinearAlgebra.RankStrict`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankStrict.agda), [`LinearAlgebra.KernelBasis`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/KernelBasis.agda), [`LinearAlgebra.RowBasis`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RowBasis.agda) (ingredients) | P; C-fin proposed (T15a) | Linear-algebra core: nullity f(T)^j stabilises by j≤n; stable value = deg f · multiplicity. Lefschetz trace formula is an external classical input. **Executability caveat:** recovering #X(𝔽_{p^m}) from congruences for *all* λ≠p is not a finite computation without an a priori bound; the executable content is the char-poly-from-ranks lemma, not the zeta function. |
| Cor. 10.8 Frobenius classes via r_e = ℓ ker(T_c^e−1) and double Möbius inversion | [`Group.CodeCut`](../src/Group/CodeCut.agda), [`Group.ExactIndex`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Group/ExactIndex.agda), [`Group.FiniteProduct`](../src/Group/FiniteProduct.agda), [`Group.FiniteQuotient`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Group/FiniteQuotient.agda), [`Group.ImageInequality`](../src/Group/ImageInequality.agda), [`Group.ImageQuotient`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Group/ImageQuotient.agda), [`Group.IndexSequence`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Group/IndexSequence.agda), [`Group.SubgroupRank`](../src/Group/SubgroupRank.agda), [`Group.SubgroupRankExample`](../src/Group/SubgroupRankExample.agda), [`Group.SuccessiveObservations`](../src/Group/SuccessiveObservations.agda), [`Group.SuccessiveObservationsChain`](../src/Group/SuccessiveObservationsChain.agda), [`Group.SuccessiveObservationsExample`](../src/Group/SuccessiveObservationsExample.agda), [`Group.SuccessiveObservationsProduct`](../src/Group/SuccessiveObservationsProduct.agda), [`Arithmetic.MultilinearAct`](../src/Arithmetic/MultilinearAct.agda) (Möbius pattern), [`Lattice.ExponentVectors`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Lattice/ExponentVectors.agda) (divisor lattice) | M; C-fin proposed (T15b) | Identity verified by hand on Γ=ℤ/2 (r₁=1,r₂=2 ⇒ n₁=0 for τ≠c; r_e=2 ⇒ n₁=2 for τ=c). Needs a divisor-sum/φ/µ library (gcd(d,e)=Σ_{b|d,b|e} φ(b); two Möbius inversions). Cycle-rank lemma: ker(permutation−1) = cycle-constant vectors, dim = #cycles, *any characteristic* — finite and clean. |

**Structural observation (challenge to the paper's programme).** In R₀ every old object has categorical trace zero (Thm. 10.1). Hence *no positivity of Hodge-index type can come from categorical traces in this rigid enlargement*: Euler characteristics of H(X)⊗i(M) vanish identically. Prop. 10.7 deliberately uses ranks of kernels instead. Any future "positivity from the rigid structure" (Problem 12.3/12.4) must therefore live in a *different* inflexible category or use a non-trace pairing. The paper acknowledges the trace-zero fact but does not draw this consequence explicitly; it is a real restriction on the programme.

### 2.10 Paper §11 — Deductions (Theorem D)

| Paper item | ATG coverage | Coverage |
|---|---|---|
| Def. 11.1 Pos(L,δ) | — | M as proof (open; equivalent to RH for ζ_L when δ↗½ — paper states this). The *statement* is formalizable given prime-counting + Artin-symbol infrastructure; proving it is the whole arithmetic content. |
| Thm. 11.2 Pos ⇒ zero/pole-free half-plane for Artin L | — | M. Landau's lemma, Mellin transforms, Heilbronn characters, orthogonality. Proof checked by hand (residue at β₀ is (|C|/(β₀|Γ|))·θ_{β₀}(C); θ real at real β₀ by conjugation of zeros; Σ|C|θ(C)=|Γ|n₁(β₀)=0 since ζ has no zero in (0,1)). Genuine analytic gap; do not attempt without an analytic library. |
| Cor. 11.3 RH for Dedekind zeta from Pos for all δ<½ | — | M (functional-equation bookkeeping formal given analytic inputs). |
| Thms. 11.4, 11.5, 11.7 (formal source) | [`Arithmetic.EqualitySelector`](../src/Arithmetic/EqualitySelector.agda) is the ring-level counterpart of *one* Lean module from this source chain | External, unverified. Formalize only as hypothesis records, never as theorems. |
| Length axioms (L1),(L2); Prop. 11.6 | trivial contrapositive | C-fin proposed (fold into T16) |
| (Comp)/(Deg) | [`Arithmetic.MultiplicityFootprint`](../src/Arithmetic/MultiplicityFootprint.agda), `FootprintRank`, [`Arithmetic.HermiteTop`](../src/Arithmetic/HermiteTop.agda), [`Arithmetic.MultiplicityBoxDuality`](../src/Arithmetic/MultiplicityBoxDuality.agda) (finite jet analogues) | M (the p-adic/height statements); P (structural analogue, T16 — **not** an instance of (Comp); see §4.7). |
| Thm. 11.8 threshold ⇒ abc with K_n = 2^{2^{2^{12n+90}}} | [`Arithmetic.LevelCount`](../src/Arithmetic/LevelCount.agda), ℕ pow arithmetic (foundational) | **C-fin proposed (T14)** — fully elementary after exponentiation. Constants verified by hand: B_{n+2} ≤ 2^{2^{12n+89}} = y; e^y ≤ 2^{2y} ≤ K_n; final exponent (1+ε)/(ε−δ) ≤ 2+2/ε. Base-2 version is cleaner (§5, T14). |
| Mason–Stothers model (polynomial abc) | [`Arithmetic.PolynomialBounds`](../src/Arithmetic/PolynomialBounds.agda), [`Arithmetic.WeightedPolynomialTaylor`](../src/Arithmetic/WeightedPolynomialTaylor.agda), [`Arithmetic.HermiteInterpolation`](../src/Arithmetic/HermiteInterpolation.agda), [`Reduction.Univariate`](https://github.com/verify-right/agda-polynomial-algebra/blob/develop/src/Reduction/Univariate.agda) | M; substantial proposed (T18). Needs polynomial gcd/squarefree/rad; char-p caveat (Wronskian vanishes on p-th powers; Hasse-derivative version is research). |

### 2.11 Appendix A axioms

(O1)–(O7): equivariance/scaling/product shadows in `UltrametricPartition`, `FrobeniusLeg`, `KroneckerRank`; Gaussian laws M. (A2) independence: `KroneckerRank`, `TensorIntersection` C-fin. (A3) density: M (metric). (A4) local models: §2.4. (A5) product inequality: `Arithmetic.AdelicComparison`, `ShtukaBudget` are candidate shadows [SI: exact comparison]. (A6) reduction: `SmithImage`/`SmithFibre`, `SaturationDefect` P. (E1)–(E6): §2.5; (E5) norm formula free case C-fin via `SmithValuation`. (T1)–(T10): rational chains T11; completeness M (paper also incomplete).

---

## 3. Constructive reconstruction: principles and obstructions

### 3.1 Reals, completeness, Gaussian laws
- **ℝ-ranks → ℚ or ℕ.** ATG's pattern (ℕ-valuations + `Lattice.NormalisedTable` embedding) already implements the paper's "exponentiate and clear denominators" move (`AdelicComparison` raises both sides to 2q). Every *inequality* in the paper that is a comparison of exponentials of linear forms in logs becomes a ℕ/ℚ inequality.
- **ℝ-indexed filtrations → finitely-valued chains.** The paper itself only ever uses finitely many values on [0,1] (Def. 5.1) and finitely many steps for λ_p (Thm. 5.2(e)). Common-denominator periodic chains are therefore *not a weakening* for any stated finite theorem.
- **Gaussian laws → moment/PSD obstructions.** The non-PSD Gram fact (Thm. 3.1(d)) is rational. The *existence* of Gaussian structures is open classically; no formalization can supply it. The group-algebra model (Problem 12.1) is exact at finite M for the lattice/independence/sum structure, with binomial rather than Gaussian laws — formalizable now (T1b).
- **Genuine obstruction:** NPC midpoint uniqueness, metric completeness, Landau's lemma, and the Gaussian CLT are not finitely reducible. They should remain outside ATG's scope.

### 3.2 Abelian categories → presentations
The paper's ambient categories (ranked, arithmetic, 𝒜_I, C_O, Serre quotients) are all *abelian categories with a generator and exact functors*. ATG's constructive replacement is the Freyd-presentation pattern: objects = matrices modulo relations, weak kernels as operations (`Freyd.Kernel`, `FieldKernel`, `Integer.WeakKernel`). The missing keystone is **Posur's abelian-ness theorem (index: "Theorem 6.3 is not formalized")**. Until it is proven, categorical claims (biexactness, Serre quotient universal property, rigidity no-gos) should be stated as *concrete matrix/presentation theorems*, which is how ATG already handles second isomorphism, row intersection, homology.

### 3.3 Measurable models → finite families
Example 2.3(d), Prop. 3.4, Example 4.6 use measurable fields. Their *mathematical content* in each cited instance is a finite mixture (two points, two planes, two lines). Constructive replacement: product categories Vect×Vect with rational-weighted rank, or `Lattice.NormalisedTable` tables. The uniform no-go theorems (8.3, 9.3) need binomial tail bounds (ℚ, explicit) — finite but not yet in the index [SI: agda-probability `Counting`].

### 3.4 ∞-categories → combinatorial shadows
§10's dg/stable machinery is out of reach under `--safe --without-K` without major foundations. The *oriented Brauer diagram combinatorics* (objects = words, morphisms = matchings labeled by basis maps, composition kills closed loops) is a finite algebra per Hom-space and is worth formalizing as a 1-categorical shadow (T10/T20), clearly labelled as such. The universal property, SH(S), and realisations are not.

### 3.5 Witt vectors, Frobenius lifts
ATG already has the finite arithmetic: `Arithmetic.GhostLift` (p^L ∣ w_m(x)−w_m(y)), `WittCarry`/`WittCarryPrime` (carry cocycle, p·c = x^p+y^p−(x+y)^p), `IntegerFermat`, `IntegerDwork` (Dwork criterion with unique coordinates), `IntegerModRing`. Full W(k) as an inverse limit is missing; truncations W_n(𝔽_p) via ghost coordinates are finite and executable (T19). **Novikov/Hahn series are not needed** for any finite theorem of this paper; they would only serve the (optional) completion of local models.

### 3.6 Without-K / no-postulates discipline
Follow existing ≈-setoid conventions; avoid funext-dependent packaging; keep all equivalences as explicit mutual maps with round-trip proofs (the index's pervasive pattern: `split-join`/`join-split`, `to-from`/`from-to`, `dual-sound`/`dual-complete`). Decidability is available on all finite types used (subsets, nodes, primes up to bounds).

---

## 4. The six theorems A–F, and the requested topic list

### 4.1 Theorem A (tripod)
Finite content: rational moment computation + non-PSD Gram (T1); group-algebra tripod at M=1 is the M₃ lattice in the interval [(xy),(x,y)] of 𝔽₂[x,y]/(x²,y²) — three 2-dim ideals (x),(y),(x+y), pairwise meets (xy), pairwise sums (x,y), defect D of dimension 1, inclusion–exclusion cell −1. **Verified by hand; matches `ThreeFlagCounterexample`'s −1 and `ThreeLinesF2`'s defect 1.** This unifies with `Optimize.M3Orbit`/`HN.M3*Example`. Missing: full Gaussian structure (open), NPC midpoints (analytic).

### 4.2 Theorem B (arithmetic categories, real exponents)
(b) saturation/reduction/index calculus: largely C at ℤ-scale; snake sequence counting C-fin (T9); restricted product C-fin (T8). (c) real p-lattices: rational reconstruction T11 is the flagship; completeness is open *in the paper too*.

### 4.3 Theorem C (Frobenius, reciprocity)
Descent C (`FrobeniusDescentExact`); leg bound C (`FrobeniusLeg.leg-bound`); converse failure C-fin (T5); non-descent finite truncation C-fin; reciprocity/regularity finite instances C-fin (T6); flow/Frobenius coincidence C-fin.

### 4.4 Theorem D (conditional arithmetic)
Only Thm. 11.8 is fully elementary → exponentiated ℕ lemma (T14). Thm. 11.2/Cor. 11.3 require analysis (M). 11.4/11.5/11.7 are external unverified claims. **Pos ⇔ RH-equivalence must be stated in any formalization's documentation.**

### 4.5 Theorem E (products, cohomology)
Concrete ⊠, Künneth, defect, iterates: C over discrete fields/commutative rings, with explicit homotopies (ATG stronger). Abstract biexactness on 𝒜_I: P, blocked on Freyd abelian-ness. Integral comparison: exceptional primes C-fin (T4); UC sequences counting P.

### 4.6 Theorem F (rigidity, universal theory)
9.1/9.3/9.4: M (categorical), finite obstruction instances C. 10.1 combinatorial shadow C-fin (T10). 10.2–10.6: M (∞-categorical). 10.7/10.8 linear-algebra/number-theory cores C-fin (T15).

### 4.7 Requested topics: honest mapping

| Requested topic | In the paper? | Nearest paper content | Nearest ATG | Finite formulation? |
|---|---|---|---|---|
| Moving legs | No (static leg only) | Prop. 4.5 leg(S); §7 legs remark | `FrobeniusLeg`, `FrobeniusCore.core-maximal` (canonical leg-zero core — ATG stronger) | Yes: leg calculus + core approximation; "moving legs in families" is function-field shtuka theory, absent here |
| Monoid actions | Yes | ℝ_{>0} flow (G1,G5), π_t (Thm. 5.2), ℤ by ϕ\* | `UltrametricPartition.scale`, `HN.Threshold`; T11 flow | Yes: ℤ/N-clock shifts |
| Orbit incidence | Yes (finite) | Cor. 6.4, Cor. 10.8 cycle counting | `Group.*`, `OrbitBasis.Periodic.ExactOrder` [SI] | Yes: T15b |
| Cocycle identities | Partially (descent data, §6) | Galois descent coalgebra; Witt carry implicit in §11 | `Arithmetic.WittCarry.carry-cocycle` (C, over ℤ, p≥1) | Yes: Witt carry done; finite ℤ[i] descent cocycle check proposed |
| Clock curves | **No** | Nearest: ℝ/ℤ-grading of real p-lattices (§5, parabolic weights) | T11 rational clock ℤ/N | ℤ/N-graded chains yes; "clock curves" as such absent |
| Polynomial discriminants, resultants | **No** | §11 zero estimates informally; unit-separated nodes implicitly | `VandermondeInverse` (unit-difference hypothesis = discriminant-unit), `HermiteMatrix`, `MixedRadixJets` | Yes: Vandermonde det (T3), Sylvester resultant (T18) — foundational, not paper results |
| Collision multiplicities | Implicitly (§11 jets) | Witt-coordinate vanishing orders | `MultiplicityFootprint`, `MultiplicityBoxDuality`, `HermiteTop`, `Reduction.GridJetsAll` (C, any commutative ring, unit-separated nodes — ATG far ahead) | Yes, already largely done |
| Novikov / Hahn series | **No** | Completion of local models (T3,T8,T9), not carried out | `Polynomial.ListTruncated`, `Reduction.PowerRemainder`, `TruncatedInverse` | Not needed for finite theorems; rational truncations suffice |
| Frobenius lifts, Witt vectors | Yes (§11, geometric) | Greenberg transform, Witt coordinates; (Comp) | `GhostLift`, `WittCarry`, `IntegerDwork`, `IntegerModRing` (C finite) | Truncated W_n yes (T19); full W(k) no |
| Semilinear modules | Yes | Thm. 4.4 | `FrobeniusDescentExact`, `FrobeniusCore`, `FrobeniusLeg` (C) | Done at finite scale |
| Relative positions | Yes | Joint laws, two-flag tables | `Lattice.JointGrade`, `LinearAlgebra.FlagTable`, `DiagonalCriterion` | Yes |
| Eigenvalues | Yes (kernel-rank form) | Prop. 10.7, Cor. 10.8 | T15a primary-kernel stabilisation | Yes (linear algebra); Lefschetz input external |
| Mazur's inequality | **No** | Nearest: dominance order on exponent profiles (Thm. 5.2 rel/ind; §7 slopes) | `DiagonalNecessity`, `DiagonalCriterion`, `Profile`, `Hall` (C) | The *combinatorial* dominance/restriction criterion is done. **Do not equate** with Newton-above-Hodge for F-crystals, which is absent from both |
| Arithmetic descent | Yes | Thm. 4.4(a), §6 | `FrobeniusDescentExact` (C); Galois descent M | Additive descent done; finite Galois instances proposed |
| Tensor nilpotence | Not a paper theorem | Perturbation nilpotence implicit in §10 dg | `TriangularNilpotent`, `GeometricInverse`, `Nilpotent.perturbed` (C — ATG ahead) | Done |
| Explicit exponent bounds | Yes (needed by (Comp)) | (Comp)/(Deg) reported | `SmithBudget`, `DeterminantGrading`, `SymmetricPowerDivisibility` (explicit quotients), `GhostLift`, `WeightedCutoff` (C — ATG ahead) | Done; jet-length direction T16 |
| Tate weights | **No** | Nearest: parabolic/Hodge–Tate-like ℝ/ℤ weights (§5) | T11 rational weights | Rational weights yes; Tate-weight theory absent |
| Resonance primes | **No** | Nearest: exceptional primes of Prop. 8.4; (1,0),(1,p) example | `Integer.BaseChangeExample`, `SmithMinor`, `RationalRank` | Yes: T4 exceptional-prime certificate |
| Residual obstructions | Yes | Q[p] defect (Thm. 4.2(c)); non-regular residues (Ex. 6.5) | `SaturationDefect`, `SmithDefect`, `IntersectionDefect`, T6 | Yes |
| Cyclotomic ultrametric monoids | **No** as named structure | Sym(Ω_I) actions, powers monoid; 𝔽_q^× orbits | `UltrametricPartition`, `OrbitBasis` [SI] | Only if independently motivated; deprioritize |
| Reconstruction of valuations | Yes | Thm. 5.2(f) (norms ↔ lattices) | `UltrametricPartition.from-partitions` (C: nested decidable equivalences ⇒ ultrametric) | Finite reconstruction done; p-adic norm bijection M |

---

## 5. Critical review

### 5.1 Paper
1. **Pos is not weaker than RH.** Pos(L,δ) for all δ<½ ⇔ RH fоr ζ_L (paper, after Cor. 11.3, via effective Chebotarev). The conditional deductions are honest but the hard input is equivalent to the target. Any ATG formalization must document this.
2. **abc constants are triple-exponential** (K_n = 2^{2^{2^{12n+90}}}); formally fine, practically vacuous. Arithmetic of constants checked and correct (B_{n+2} ≤ 2^{2^{12n+89}}; e^y ≤ 2^{2y}; exponent bound loose but valid).
3. **Trace-zero obstruction to positivity in R₀** (§2.9 above): a structural constraint the paper does not spell out.
4. **Prop. 10.7 executability:** "determine" uses all λ≠p; a finite computation needs an a priori bound on #X(𝔽_{p^m}). The formalizable core is the kernel-rank → char-poly lemma.
5. **Hidden generator dependency in §4:** bounded-torsion is a Serre subcategory, but the quotient argument needs (Z1) to exclude unbounded torsion; a formalization must carry the generator axiom explicitly.
6. **Thm. 8.3/9.3 limit arguments are unnecessary for fixed finite configurations** — the exact finite obstruction (negative cell / rational non-PSD Gram) is stronger and cheaper; ATG already has it.
7. Verified by hand with no error found: Thm. 3.1(a),(d); Prop. 3.5(c); Lemma 9.2; Cor. 10.8 (ℤ/2 test); Thm. 11.2 residue/orthogonality step (needs the standard conjugation argument making θ_{β₀} real at real β₀); Thm. 11.8 constants.
8. **Convention note:** paper θ^f=1 vs. АТG σ^{f+1}=id — off-by-one, not mathematics.

### 5.2 ATG index (requires source inspection)
1. **Contradiction:** `SymmetricPowerDeterminantGeneral.det-sym` row claims every commutative ring; "Assumptions and scope" says the identity over arbitrary commutative rings is *not proved* (proved over ℤ). Likely stale scope note. **[SI]**
2. **Contradiction:** `MultiplicityOrthogonality` row says m-variable case and Thms. 5.10/5.13 not proved; `MultiplicityBoxDuality` row reports 5.6 (both halves) and 5.10. Likely superseded scope note. **[SI]**
3. **Truncated rows:** `LinearAlgebra.ConditionalInformation` ("q^(rank B)·") and `ZK.PerfectHiding` (statement cut off). **[SI]**
4. `FrobeniusLeg` row says trace-dual descent not formalized; `FrobeniusDescentExact` row reports it unconditional. Scope evolution; confirm. **[SI]**
5. `SaturationDefect`: identification with Λ(uS)/uΛ(S) explicitly *cited, not proved* — genuine gap matching paper Thm. 4.2(c).
6. `ShtukaBudget` "drops the kernel correction of `MatrixCorrection…length-law`" — confirm exact δ definition and hypothesis before reuse in T13. **[SI]**
7. Freyd "Theorem 6.3 is not formalized" — the key foundational blocker for §8-style categorical claims.

---

## 6. Applications (mechanisms, not speculation)

- **PQC / coding:** `SmithImage`/`SmithFibre` (exact model counts mod p^k), `SaturationIndex.index-invariant` (basis-independent indices), `DiagonalCriterion` (executable lattice-containment test), `MultiplicityCodeInjectivity`/`MultiplicityFootprint`/`MultiplicityBoxDuality` (certified multiplicity-code dimensions and duals, any commutative ring with unit-separated nodes), `VandermondeInverse`/`HermiteInterpolation` (certified interpolation), `Tensor.RankOne`, `Tensor.BorderFlattening` (border rank ≥ flattening rank — tensor lower bounds).
- **QEC:** `QEC.CSSCleaning` (cleaning lemma, erasure criterion), `LogicalSupport` (logical dimension on regions), `SupportCalculus`/`ProductDistance` (Bravyi–Hastings bounds), `ChainIsoDistance` (**certified caution:** chain isomorphism doesn't preserve distance, [[4,2,1]] vs [[4,2,2]]), `Char2Kunneth`/`KunnethCore`, `ReducedOperator`.
- **FHE:** `Reduction.RemainderLaws`/`AllVariablesLaws` (certified normal forms in R[X]/(G^r) — RLWE-style plaintext rings), `TruncatedInverse` (inverses mod Xⁿ), `MultilinearAct`/`TensorInterpolation` (certified coefficient↔evaluation slot transforms, `act-iso`), `GhostLift`/`WittCarry` (certified p-adic digit/carry identities underlying digit-extraction routines — *not* a claim of verified bootstrapping).
- **ZK:** `Arithmetic.EqualitySelector` (quadratic equality constraints via coefficient extraction, degree gap 2MD+M² — already the ring-level counterpart of the Alpöge Lean module), `WireRewrite`+`ConnectedSelector`+`SelectorCount` (selector-compression soundness *and* the connectedness-precondition counterexample: shared selector 2 vs. independent 4), `SignedDuality`/`SignedComposition` (D(D(R))=R, D(S∘R)=D(S)∘D(R), 𝔽₃ check), `Presentation.Compose` (variable elimination), `Relation.Witness` interchange, `ZK.PerfectHiding` [SI], `HermiteMatrix`/`MixedRadixJets` (batched multiplicity openings).
- **Certified algorithms:** `RecursiveCancellation`/`GradedRecursiveCancellation` (executable homology reduction), `RowBasis`/`KernelBasis`, `reduceAll` (grid-ideal normal forms), Smith certificate checking (U·A·V=D by multiplication).
- **Functional programming / compositional verification:** `PayloadSplit`, `WidthBuckets`, `SubsetIndex`, `NoncommutativeSolver` (operator-identity normalization), `SpecialContraction.Compose` (incremental homotopy), `WireRewrite.substitute` (modular rewriting under arbitrary client contraction).
- **Foundations:** general Cauchy–Binet, Vandermonde determinant, resultant/discriminant, divisor-sum Möbius, binomial tails, polynomial gcd/squarefree, snake lemma, Freyd abelian-ness.

---

## 7. Prioritized roadmap

Difficulty: S (days), M (weeks), L (months), R (research). All statements below are *proposed*; examples are *predicted* `refl` checks.

### Tier 0 — immediately implementable

**T1. TripodGram + TripodMoments (rational tripod).**
*Statement:* Over ℚ, G with G_ii=(1,1,1,½), G_{i4}=½, G_{ij}=0 (i,j≤3), v=(½,½,½,−1): vᵀGv = −¼. Moment table for partitions of {0,1}² in units of log 2. Probabilistic corollary stated conditionally on a finite PSD-Gram lemma.
*Builds on:* `Lattice.NormalisedTable`, `Lattice.JointGrade`, `Matrix.SquareRing` over ℚ [SI: ℚ-matrix ops].
*Missing:* none essential; PSD-Gram lemma optional (foundational probability).
*Strategy:* direct computation; `refl`.
*Example:* Gv=(0,0,0,¼), vᵀGv=−¼.
*Destination:* ATG (`Lattice.TripodGram`). Difficulty S. Paper: Thm. 3.1(a),(d).

**T1b. TripodInstances (unification).**
*Statement:* Three refl-certified instances of the tripod lattice: abstract M₃; three lines in 𝔽₂²; ideals (x),(y),(x+y) in 𝔽₂[x,y]/(x²,y²) (interval [(xy),(x,y)] ≅ M₃). Each: defect dim 1, inclusion–exclusion cell −1.
*Builds on:* `Optimize.M3Orbit`, `ThreeLinesF2`, `ThreeSubspaceDefect`, `ThreeFlagCounterexample`, `Reduction.AllVariables` (quotient ring), `Lattice.Interval`.
*Missing:* none. *Strategy:* compute ideals/bases by enumeration; `refl`.
*Example:* group-algebra instance: dims 2,2,2; meets dim 1; sums dim 3; cell 3−(6−3+1)=−1 (verified by hand).
*Destination:* ATG (`Lattice.TripodInstances`). S. Paper: §3, Problem 12.1 second model at M=1.

**T2. ProductExpansion.**
*Statement:* Σ_{Κ⊆Fіn m} ∏_{k∈K} ν_k = ∏_k (1+ν_k), commutative semiring.
*Builds on:* `Presentation.SubsetIndex`, `Finite.SumRing`, `DeletionComplex` cone recursion.
*Strategy:* recursion on first element. *Example:* ν=(1,2,3) ⇒ 24.
*Destination:* foundational (`Finite.SumRing`). S. Feeds T13.

**T3. VandermondeDeterminant.**
*Statement:* det(aᵢᵏ) = ∏_{i<j}(aⱼ−aᵢ), any commutative ring.
*Builds on:* `VandermondeInverse`, `Matrix.Determinant` [SI], `Reduction.MonicCancel`.
*Strategy:* row-subtraction induction factoring (aᵢ−a₀).
*Example:* nodes (0,1,3): det 6.
*Destination:* foundational (agda-linear-algebra). S. Bridges unit-separation hypothesis to a computable discriminant certificate; feeds T18.

**T4. ExceptionalPrimes / ResidueRankStable.**
*Statement:* A : ℤ^{m×n}, r = smith-rank, d = greatest determinantal divisor (nonzero). p ∤ d ⇒ rank_{𝔽_p}(A mod p) = r. Corollary: exceptional primes of a fixed arrangement divide an explicit product of minors (Prop. 8.4 finiteness, finite form).
*Builds on:* `SmithMinor.greatest/nonzero`, `RationalRank`, `ModularFibre.to-diagonal`, `SmithResidue`, `IntegerModRing`, `Integer.BaseChangeExample`.
*Missing:* unimodular-mod-p invertibility (adjugate) [SI: likely in `Matrix.Determinant`].
*Strategy:* minor nonzero mod p ⇒ ≥r; Smith transport + p∤∏dᵢ ⇒ ≤r.
*Example:* [[1,0],[1,2]]: p=3 rank 2, p=2 rank 1.
*Destination:* ATG (`Arithmetic.ResidueRank`). S–M. The finite content of "resonance primes".

**T5. TwoFibreFrobenius (finite Example 4.6).**
*Statement:* Over 𝔽₄ (or 𝔽_{p²}), pairs (S₁,S₂) with rank (r₁+r₂)/2; S=(L,L′), L=span(1,ω), L′=span(1,ω²): (i) ℓ(t^{(p)}S)=ℓ(tS) ∀t; (ii) S∩ΦS=0, leg=1; (iii) no scalar-twist Frobenius structure stabilises S.
*Builds on:* `FrobeniusLeg`, `RankRelative`, `Freyd.F2` pattern; 𝔽₄ via `Reduction.UnivariateIdeal` (X²+X+1 over 𝔽₂) if not already available [SI].
*Strategy:* dim t^{(p)}L = dim tL′ by twist bijection; general lemma + refl spot checks.
*Example:* ω²=ω+1; L∩L′=0.
*Destination:* ATG (`LinearAlgebra.FrobeniusTwoFibre`). S–M. **Must use the pair/mixture, not the direct sum** (§2.3 warning).

**T6. GaussianResidueExample (finite §6).**
*Statement:* ℤ[i]=ℤ[X]/(X²+1); Λ⊗Λ via `Reduction.AllVariables`; S=ker(mult)=⟨X−Y⟩; residues at (2+X),(2−X) over 𝔽₅ carry i≡3, i≡2; conjugation swaps them (Thm. 6.2(c) instance); weighted ranks differ for α≠½ (Ex. 6.5 instance).
*Builds on:* `Reduction.UnivariateIdeal`, `AllVariables`, `IntegerModRing`, `Presentation.Subspace`.
*Strategy:* `reduceAll` + mod-5 evaluation; `refl`.
*Destination:* ATG example (`Arithmetic.GaussianResidueExample`). S.

**T7. ChebyshevShadow.**
*Statement:* ∏_{n<p≤2n} p ∣ C(2n,n) and C(2n,n) ≤ 4ⁿ (ℕ).
*Builds on:* `LevelCount`; primality/factorial divisibility (agda-number-theory [SI]).
*Example:* n=5: 7 ∣ 252.
*Destination:* foundational NumberTheory or ATG. S. Classical shadow of (P2).

**T8. RestrictedProduct (finite Prop. 4.3).**
*Statement:* Subgroups of ℤ/n ↔ ∏_{p|n} subgroups of ℤ/p^{v_p(n)}; X=∩X_p; length additivity. Generalisation to Smith-diagonal torsion modules.
*Builds on:* `ComaximalCRT`, `IntegerModRing`, `SmithFibre`, `QuotientGroup`, `ExactIndex`.
*Strategy:* explicit CRT idempotents (Bézout); enumeration match.
*Example:* n=12: 6 ↔ 3·2.
*Destination:* ATG (`Arithmetic.RestrictedProduct`). S–M.

**T9. SnakeCounting (numerical Thm. 4.2(c)).**
*Statement:* For finite p-groups C=⊕ℤ/p^{aᵢ}: |C[p]|=|C/pC|=p^n. If B/A torsion: ℓ(A/pA)=ℓ(B/pB); reduction defect = ℓ(C/pC) ≤ I_p.
*Builds on:* `ScalarImage`/`PrimePowerImage`, `SmithImage`/`SmithFibre`, `ExactIndex`, `IndexCorrection`, `SaturationDefect`.
*Strategy:* excess formulas at k=1; alternating-sum counting.
*Example:* C=ℤ/2⊕ℤ/4: both sides 4.
*Destination:* ATG (`Arithmetic.ReductionDefect`). S. Object-level snake lemma deferred (Tier 2).

**T10. BrauerTraceZero + Hom-identification (finite Thm. 10.1 shadow).**
*Statement:* For finite label sets with basis Homs: Hom_B(M₊,N₊) ≅ Hom_E(M,N) (unique matching); rigid trace of any one-letter endomorphism = 0 (closing a strand creates a killed loop).
*Builds on:* `Matrix.SquareRing`, `Finite.SumRing`, `NoncommutativeSolver`.
*Strategy:* combinatorial definitions; `refl`.
*Destination:* ATG (`Algebra.OrientedBrauerFinite`), explicitly labelled 1-categorical shadow. S–M. Full associativity/duality: T20.

### Tier 1 — substantial extensions

**T11. Rational p-lattices (flagship; §5 algebraic core).**
*Statement:* Period-N chains of ℤ-lattices with A_{a+N}=pA_a; π^{1/N}=shift; rel/ind finite sums; Thm. 5.2(a)–(e) at rational scale: lattice ops, flow group law, rel(A,π_tA)=nt, ind shift, purity, λ_p(y) with ind=mean; Prop. 7.7 finite shadow.
*Builds on:* `ExponentVectors`, `HN.Flag/Series/Slope/Threshold/WeightedDegree`, `Profile`/`Domination`, `Saturation`, `SaturationIndex`, `MatrixCorrection`, `Freyd.RowIntersection` (ℤ), `NormalisedTable`, T8, T9.
*Missing:* ℤ-submodule lattice packaging; rational arithmetic bookkeeping.
*Strategy:* Smith-diagonal exponent vectors + change-of-basis certificates; containment via `DiagonalCriterion`; indices via `smith-order`.
*Example:* n=1, β=1/3, N=3: ind=1/3; shift checks.
*Destination:* ATG (`Lattice.RationalExponent`). L. Addresses paper Problem 12.6 (algebraic part) without completion.

**T12. Cauchy–Binet + exterior powers.**
*Statement:* det(XY)=Σ_{K} det X[:,K]·det Y[K,:] (r×r mіnοrѕ); Gram–Binet det(GᵀG)=Σ det(G_K)²; ∧^r functoriality.
*Builds on:* `ExteriorSquare` (2×2), `RectangularDeterminant` (vanishing), `MinorSelection`, `SubsetIndex`, `Positions`/`MatchingInjection`, `GradingSign`, T2.
*Missing:* increasing-tuple combinatorics beyond pairs.
*Strategy:* Leibniz expansion + tuple split; sign bookkeeping via `GradingSign`.
*Destination:* foundational (`Matrix.ExteriorPower`). M–L. Prerequisite for T13 exact constants.

**T13. PolarisationP2-ℤ (exponentiated (P2), Prop. 7.2).**
*Statement:* g injective, S saturated ⊆ ℤⁿ, Δ = Gram det, N(g,S)=∏p^{I_p}: N²·Δ(g°S) ≤ ‖g‖_∞^{2r}·∏_k(1+ν_k)·Δ(S). All ℕ.
*Builds on:* `SmithDeterminant`/`SmithValuation`, `SaturationIndex`, `SmithHadamard`, `AMGM`, `AdelicComparison` [SI: overlap check], T2, T12.
*Strategy:* Gram–Binet + per-minor Hadamard + product expansion; index via saturation quotient.
*Example:* g=diag(2,3), S=ℤ²: N=6, Δ=1, RHS=3²·(2·2)=36 ≥ 36 ✓ (boundary case).
*Destination:* ATG (`Arithmetic.Polarisation`). M. **The single most paper-relevant substantial item.**

**T14. AbcThreshold (exponentiated Thm. 11.8).**
*Statement (parametric ℕ form):* Given B,K,y : ℕ→ℕ with y_n ≥ B_{n+2}, K_n ≥ 2^{2·y_n}, y_n ≥ 1, and hypothesis "c ≥ 2^{B_j} ⇒ c^{j−1} < rad(abc)^j" for j=n+2: then c^{n+1} ≤ K_n^{n+1}·rad^{n+2}. Finіteness сorollаry fоr ratiοnal ε.
*Builds on:* ℕ pow monotonicity (foundational), `rad`/coprimality (agda-number-theory [SI]).
*Strategy:* two-case split (verified by hand, §2.10); base-2 avoids e-vs-2 conversion; constants instantiated symbolically, never numerically.
*Example:* structural checks with abstract B,K; n=0 case c<r² trivial.
*Destination:* ATG (`Arithmetic.AbcThreshold`), documented as **conditional** on the unproved threshold hypothesis. M. High visibility, fully elementary.

**T15. PrimaryKernel + FrobeniusClassCount.**
*(a)* nullity f(T)^j stabilises by j≤n (strict-increase bound); *(b)* ker(permutation−1) dim = #cycles (any char); r_e=Σ_d gcd(d,e)n_d; n₁=Σ_b (µ(b)/φ(b))Σ_{e|b}µ(b/e)r_e (ℚ or cleared denominators). *(c)* stable nullity = deg f·multiplicity (needs 𝔽_q[t]-Smith — defer to foundational).
*Builds on:* `RankStrict`, `KernelBasis`, `Reduction.Univariate` (monic division over 𝔽_q[t]), `MultilinearAct` (Möbius pattern), `ExponentVectors`, `Group.ExactIndex`, `OrbitBasis` [SI].
*Missing:* divisor-sum φ/µ library (foundational); 𝔽_q[t] Euclidean/Smith for (c).
*Examples:* companion((t²+1)²) over 𝔽₃: nullities 2,4; Γ=ℤ/2: (r₁,r₂)=(1,2)⇒n₁=0; (2,2)⇒n₁=2 (verified by hand).
*Destination:* (a),(b) ATG `Arithmetic.FrobeniusClassCount`; divisor sums foundational. M.

**T16. JetLength (structural (Comp) analogue).**
*Statement:* Package L1/L2⇒Prop. 11.6 abstractly (trivial contrapositive); separately certify the jet dichotomy: footprint-injective (zero estimate below threshold) + `FootprintRank.spanning` (auxiliary existence), with explicit k,N bounds over 𝔽_q.
*Builds on:* `MultiplicityFootprint`, `FootprintRank`, `HermiteTop.dual-representation`, `MultiplicityBoxDuality`, `Reduction.Footprint`, `MultiplicityCodeInjectivity`.
*Honesty:* this instantiates the *role* of (Comp) in Mason–Stothers-style arguments, **not** the paper's L1/L2 at integer/Witt points; (Deg)/height comparison stays open.
*Example:* extend the 0,1,3,6,10,12 dimension table to a length-certificate table.
*Destination:* ATG (`Arithmetic.JetLength`). M.

**T17. SaturationAdjunction + purity packaging.**
*Statement:* X ⊆ S^sat ⇔ X_ℚ ⊆ S_ℚ as a Galois connection on presented lattices; meets preserved; S∩pⁱℤⁿ=pⁱS packaged.
*Builds on:* `Saturation`, `RowIntersection` (ℤ), `Lattice.Maps`, `RationalRank`. S–M. ATG.

**T18. PolynomialAbc / Resultant / Discriminant (research-flavoured).**
*Statement:* Mason–Stothers over char-0 fields via Wronskian; Res(f,g)=det Sylvester; disc=Res(f,f′)/lc; disc unit ⇔ unit-separated nodes (bridges T3 to `VandermondeInverse`).
*Builds on:* `PolynomialBounds`, `ListTaylor` [SI], `Reduction.Univariate`, T3.
*Missing:* polynomial gcd/squarefree/rad (Euclidean via monic division — substantial foundational); char-p Hasse version is research (Wronskian vanishes on p-th powers).
*Destination:* foundational polynomial library. L.

**T19. TruncatedWitt.**
*Statement:* W_n(𝔽_p) via ghost coordinates; Frobenius/ghost identities; carry cocycle coherence; Dwork criterion at finite level.
*Builds on:* `WittCarry`, `GhostLift`, `IntegerDwork`, `IntegerModRing`, `TruncatedInverse`. M. ATG/foundational.

**T20. BrauerWords full (associativity, symmetry, duals).**
*Builds on:* T10, `NoncommutativeSolver`, `KroneckerRing`. Path-normal-form argument (paper's sketch). M–L. ATG; still only a 1-categorical shadow.

**T17-lemma. BinomialTail (ℚ).**
*Statement:* explісіt bоund οn Σ_{j<h} C(r,j)c^j(1−c)^{r−j} with constructive r(h,ε).
*Builds on:* `LevelCount`, `AMGM`; agda-probability `Counting` [SI]. Foundational. M. Makes Lemma 9.2/Thm. 9.3's analytic step finite and quantitative.

### Tier 2 — open research / genuine gaps (do not schedule as implementation)

1. **Gaussian structure existence** (Problem 12.1): open classically; T1b gives the finite M=1 model only.
2. **Pos / (Comp) / (Deg)** at integer points: the arithmetic core; equivalent-to-RH caveat; external Lean claims unverified.
3. **Thm. 11.2 / Cor. 11.3**: analytic library (Dirichlet series, Landau, functional equations) — out of scope.
4. **§10 ∞-categorical layer** (Thm. 10.2, Cor. 10.3, Thm. 10.6, realisations): stable ∞-categories under `--without-K` — foundational research.
5. **Freyd abelian-ness (Posur 6.3)** and full snake lemma: key foundational blockers for categorical packaging; high payoff, substantial.
6. **Completeness (T3,T8,T9), regularity of shtukas, (E1), (A5) from polarisation**: open in the paper itself.
7. **Abstract rigidity no-gos (9.1, 9.3, 9.4)**: need tensor-category infrastructure; finite obstruction instances already covered.
8. **Goldman–Iwahori full bijection, Dedekind ideal factorization, general (E5)**: number-theoretic infrastructure beyond current scope.

### Dependency order
T2 → T12 → T13; T3 → T18; T8,T9 → T11; T10 → T20; T15b ← divisor-sums (new foundational); T15c ← 𝔽_q[t]-Smith ← `Reduction.Univariate`; T14 ← ℕ-pow lemmas + rad; T16 ← existing footprint library (no blockers); T1,T1b,T4,T5,T6,T7 independent.

---

## 8. Source-inspection checklist [SI]

1. `SymmetricPowerDeterminantGeneral` vs. Assumptions bullet (contradiction).
2. `MultiplicityOrthogonality` vs. `MultiplicityBoxDuality` scope (contradiction).
3. Full statements of `LinearAlgebra.ConditionalInformation`, `ZK.PerfectHiding` (truncated rows).
4. `FrobeniusDescentExact` two-sided inverse at matrix level; `OrbitBasis.Periodic.ExactOrder` hypotheses.
5. `Saturation.Split` exact purity/recover shapes; `ShtukaBudget` δ definition vs. `MatrixCorrection`.
6. `AdelicComparison`/`SmithPivotValuation` exact inequality vs. (P2) constants (avoid duplicating T13).
7. ℚ-matrix infrastructure (`SquareRing` over ℚ); 𝔽₄ availability; adjugate/unit-det invertibility in `Matrix.Determinant`.
8. agda-probability `Counting`: binomial tail bounds present?
9. agda-number-theory: primality decidability, factorial valuations, rad, infinitude of primes, φ/µ.
10. `Polynomial.ListTaylor`: formal derivative extraction for T18.
11. `Integer.Smith` certificate shape (U·A·V=D) for T4 transport.
12. `Lattice.BirkhoffValuation` hypothesis "repetition-free enumeration" — reuse cost in T1b/8.3 packaging.

---

## 9. Conclusion

The attached paper and ATG are complementary rather than competing. The paper's *finite algebraic skeleton* — tripod obstruction, defect homology, Künneth, Frobenius descent and legs, saturation/index calculus, Smith arithmetic, Birkhoff valuation — is largely certified in ATG already, often more generally (arbitrary commutative rings/abelian groups, explicit homotopies, executable certificates). The paper's *analytic and higher-categorical superstructure* (Gaussian laws, NPC geometry, Serre/∞-categories, Landau/Lefschetz, and the unverified (Comp)/(Deg)/Pos inputs) is genuinely missing and, for the most part, should remain out of scope: some of it is open mathematics, some is equivalent to the conjectures it targets.

The highest-value constructive contributions are therefore: (i) the rational tripod certificates (T1/T1b), which make the paper's central obstruction exact and executable; (ii) rational p-lattices (T11), supplying the local-model layer without completion; (iii) the exponentiated polarisation inequality (T13) and abc-threshold lemma (T14), which certify the paper's slope calculus and its one fully elementary deduction in pure ℕ arithmetic; (iv) exceptional-prime, reciprocity, and two-fibre Frobenius examples (T4–T6), turning the paper's measurable/number-field examples into `refl` checks; and (v) the jet-length and primary-kernel directions (T15/T16), which build the finite infrastructure that any future attack on (Comp) would need — while stating plainly that they do not prove it.
# Tensor geometry by publication

[Source index](THEOREM-INDEX.md) · [Euclidean geometry](#euclidean-geometry) · [Arithmetic geometry](#arithmetic-geometry) · [Research questions](#research-questions)

Checked boxes below refer to finite Agda results. The numbered statements in the discussion are paper results. Proposed proofs and experiments remain unchecked in Agda.

## Placed tensors

Tokuhiro Eto’s [*The Integers We Thought We Knew*, v1, Definitions 3.1–3.2 and Theorems 3.4–3.5](https://hexagonmath.org/pdf/2612.04265v1#page=8) separates the assumptions used to **evaluate** a tensor from those used to **construct** a functional. The following implications concern rational tensors with finitely many legs placed in the real plane.

| Input | Consequence | Extra work for the next application |
|---|---|---|
| A separate linear map at each leg witnesses restriction. Write S ≤ T when T supplies S. | Restriction respects partywise product and block direct sum. Regrouping legs at a site permits arbitrary maps on the grouped space. | A map across a whole cut need not split into maps on the original legs. |
| A preflat F has F(0) = 0, monotonicity on nonzero outputs, log additivity on nonzero products, invariance under regrouping at equal positions and binary wire cost distance × log 2. | A label of size q shared on a nonempty site set costs w log q, with w half the convex hull perimeter. A segment has w equal to its length. | For w > 0 set R(T) = exp(F(T)/w) for T ≠ 0 and R(0) = 0. This R is superadditive on direct sums. |
| A flat also bounds F(S+T) by max(F(S), F(T)) plus the binary shared-label cost whenever all three tensors are nonzero. | Exactly the missing reverse inequality for R on block direct sums. R is a normalized monotone semiring homomorphism, a Strassen spectral point. | Compatibility across placements and wire normalization are extra requirements on a family of spectral points. |
| Positive homogeneity under dilation of placements | Eto’s geometric class G after matching zero conventions (Proposition 3.10). | Modular monotonicity and uniform arithmetic estimates are separate questions. |

For a triangle of side one, a shared bit costs 3/2 bits. A single cut sees rank two, hence one bit. This explains why rank is useful but a single flattening cannot compute all placed values. The converse use of the theory is exact at **two sites**. Group legs, reduce a nonzero matrix of rational rank r to an identity block and back by local maps, then squeeze powers between binary wires of adjacent log sizes. Every preflat gives distance × log r ([Theorem 3.12](https://hexagonmath.org/pdf/2612.04265v1#page=14)). This recovers rank order on grouped matrices. It gives no integral Smith classification.

### Which proofs can be shortened?

1. **One interpolation construction.** Use [Bini, Proposition 4.1](https://doi.org/10.1007/BF02575865) in its rational tensor form. In [Eto, Lemma A.2](https://hexagonmath.org/pdf/2612.04265v1#page=43), integer leg weights sum to Φ in [0,D] on the support. Evaluate at D+1 distinct nonzero rationals. A row of the [Vandermonde inverse](../src/Arithmetic/VandermondeInverse.agda) extracts the coefficient at N. Multiply leg coordinates by the corresponding powers, absorb each row weight on one participating leg and synchronize the choices by a shared label on those legs. This realizes the level set Φ=N even for negative individual weights. For general polynomial local maps producing εʰ(S+εS₁+…+εᴰSᴰ) from T, take the nth power, divide each evaluation by εⁿʰ and extract the constant. This gives S^⊗n ≤ ⟨nD+1⟩ ⊗ T^⊗n for a nonempty leg set. Only the passage from polynomial overhead to price monotonicity needs a limit. [Tensor.Degeneration.Approx](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Degeneration.agda) and [Tensor.Extraction.extract](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Extraction.agda) concern approximate rank decompositions. Preserve [border flattening](../src/Tensor/BorderFlattening.agda) for that special case. General interpolation needs arbitrary source maps and enough separated nodes.
2. **Planar mean width before spectral additivity.** Use level sets to copy labels, derive submodularity for intersecting sets and convex hull invariance, and combine a progression-free triangle restriction with line cuts. In [Appendix A.1, Lemmas A.3–A.10](https://hexagonmath.org/pdf/2612.04265v1#page=43) the excess over half perimeter is nonnegative. Enlarge the set by two distant points, then cut back along supporting lines. The excess is at most πρ²/t for enclosing radius ρ and t > ρ. This replaces the support-function approximation step of Euclidean Theorem 5.3 **for a given rational planar preflat**. The density estimate and arbitrarily large t remain. Finite projection sums alone cannot give all Euclidean distances. The higher-dimensional and convex-region theorems below retain their own proofs.
3. **Direct sums by counting.** In (S ⊕ T)^⊗n project every leg to words with exactly k choices of S. Use the same permutation for each surviving word at every leg. The result is ⟨choose(n,k)⟩ ⊗ S^⊗k ⊗ T^⊗(n−k). Mixed words vanish. Use the [subset basis](../src/Arithmetic/FermionBasis.agda) and [partywise operations](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Legwise.agda). Bounding each binomial term by R(S ⊕ T)ⁿ costs only a factor n+1 after summation. For the reverse bound, pad the n+1 groups back to the full format and add them in a balanced tree. The flat sum law charges at most ⌈log₂(n+1)⌉ binary labels (Theorem 3.5). No spectral separation theorem is needed here.
4. **Convexity without curvature.** [Eto, Theorem A.11 and Lemmas A.12–A.14](https://hexagonmath.org/pdf/2612.04265v1#page=46) adapt the [OpenAI proof, Lemma 4.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf) to any flat. Euclidean Proposition 3.3 already precedes curvature. Use this shorter standalone argument for the planar client. Keep geodesic extension, shifted crossing, the squared midpoint bound and completeness for the general CAT(0) theorem.
5. **A square without an arithmetic hypothesis.** Use the same interpolation construction twice for [Eto, Theorem 7.8](https://hexagonmath.org/pdf/2612.04265v1#page=33). This bypasses arithmetic comparison for the full-support square described below. The more general modular square bounds have different hypotheses.

### Two finite proofs to extract

**Split one moving leg.** On exterior degree ℓ with 0 < ℓ < Q, contract [FermionOperators.mixed](../src/Arithmetic/FermionOperators.agda) with slices Uⱼ of a nonzero Q-letter tensor. Write L for creation and D for annihilation. The two summands have entries Σⱼ(DⱼLᵢ)βα Uⱼ and Σⱼ(LᵢDⱼ)βα Uⱼ. Their ordinary sum is Uᵢ[α=β]. Pick a nonzero slice i and diagonal subsets omitting or containing i to witness nonvanishing of each summand. [FermionResolution.resolve](../src/Arithmetic/FermionResolution.agda) and [FermionCrossing.crossing](../src/Arithmetic/FermionCrossing.agda) supply the adjacent-degree expansion. Still construct the endpoint maps using dimension R = choose(Q,ℓ) and the two interior routes using (R,R₊) and (R₋,R), where R± use degrees ℓ±1. The signed identities hold over commutative rings. The price application uses ℚ.

A finite alternative for Lemma A.13 is to bracket a rational t ∈ [1/Q,Q] by ρℓ ≤ t ≤ ρℓ₋₁ with ρⱼ = (Q−j)/(j+1). The endpoints are Q and 1/Q. The adjacent quotient is (1+1/(Q−ℓ))(1+1/ℓ) ≤ 4. Thus R₊/R and R₋/R approximate t and 1/t within factor four. This search uses integer comparisons. A real target exp(τ) needs a rational approximation with explicit slack. For Q growing as a tensor power, the flat sum penalty depends only on the placement. Divide by the power, halve the mixed-corner weight repeatedly, then use Lipschitz continuity to extend dyadic convexity. Bounded convex functions along translation lines are constant. These analytic steps remain separate.

**Copy both diagonals.** At (±1,0) and (0,±1) put T_C(h,h,k,k) = cₕₖ and zero elsewhere, with q = n+1 labels and every cₕₖ a nonzero rational. No invertibility of C is needed. Add a fifth site at the origin and four wires of size 4n+1. The centre identifies opposite wire labels. Two Vandermonde filters at degree 2n enforce g=h+v₂−v₁ and g′=k+u₂−u₁. The surviving exponent is

    6n² + (g−h)² + (g′−k)².

At degree 6n² the centre cancels cₕₖ by its reciprocal. The output is two opposite wires of size q². [EqualitySelector.filter-powers](../src/Arithmetic/EqualitySelector.agda) supplies coefficient filtering. Its quadratic identities need reindexing and the two filters still need to be assembled. Over ℚ the nodes 0,…,4n are separated. A small positive characteristic can identify nodes.

The lower bound is 8 log q ≤ F(T_C) + 4 log(4q−3). Apply it to powers of C and divide by the exponent. The upper bound from four q-letter wires meeting at the centre gives equality F(T_C) = 4 log q. This is a value theorem with auxiliary wires and degeneration. Neither a four-party exact restriction nor a classification for sparse C follows.

## Two-site arithmetic comparison

[Eto, Propositions 5.1 and 5.5](https://hexagonmath.org/pdf/2612.04265v1#page=19) suggest the following finite target. Take a nonzero integer matrix X of rational rank r. For each prime p in a finite set choose an integer matrix Bₚ of the same shape with X ≡ Bₚ mod p^bₚ and rational rank sₚ. Put E(X) = Σᵢⱼ Xᵢⱼ². Prove over the naturals

    r^r · (∏ₚ p^(bₚ · max(r−sₚ,0)))² ≤ E(X)^r.

For example, X = diag(2,3) permits B₂ = diag(0,3) and B₃ = diag(2,0) at depth one. Both ranks drop by one. The same determinant 6 pays both factors, giving 4·36 ≤ 169. No common approximant is required.

1. For X ≡ B mod M, M ≥ 1, every k-minor of X is divisible by M^max(k−rank(B),0). Eto expands columns multilinearly. An alternative using existing code is to take [Smith form](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/Smith.agda) of the corresponding k-square submatrix of B. Its rank t is bounded by rank(B) by composing minor selections in [RationalRank.Rank.maximal](../src/Arithmetic/RationalRank.agda). Apply the same unimodular maps to the submatrix of X. By `∣-sandwich`, its last k−t columns are multiples of M. Apply [Integer.ColumnBudget.columns](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/ColumnBudget.agda) with divisors 1 then M, then transport divisibility back through the inverse maps. This needs the zero-column and determinant transport lemmas.
2. Let d be the positive gcd of all r-minors of X. [SmithMinor.Certificate.greatest](../src/Arithmetic/SmithMinor.agda) sends each local divisor to d. [PrimeBudget.combine](../src/Arithmetic/PrimeBudget.agda) combines them there, using prime index p−2. Select one nonzero r-minor by `Certificate.nonzero`, deduce injectivity of its selectors by alternation and apply [SmithAMGM.Smith.Selected.index-amgm](../src/Arithmetic/SmithAMGM.agda) to get r^r d² ≤ E(X)^r. This retains a factor lost by bounding each row separately. [SmithPrimeBudget.For.minor-bound](../src/Arithmetic/SmithPrimeBudget.agda) and [SmithHadamard](../src/Arithmetic/SmithHadamard.agda) already bound the Smith weight. Step 1 links that weight to the different Bₚ.
3. **Proposed shortcut for powers.** For each p choose an r-minor Δₚ with valuation exactly vₚ(d). It exists by `Certificate.minor` and `greatest`, since otherwise p^(vₚ(d)+1) would divide d. The m-fold Kronecker power of that submatrix selects an r^m-minor of X^⊗m. By [Matrix.KroneckerDeterminant.det-⊗](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/KroneckerDeterminant.agda) its determinant is Δₚ^(m r^(m−1)) for m ≥ 1. Apply step 1 to this minor and an approximant Yₚ,ₘ of rank sₚ,ₘ. This gives

       bₚ,ₘ · max(r^m−sₚ,ₘ,0) ≤ m r^(m−1) vₚ(d).

   This route needs only the selected product coordinates, avoiding a general rational rank-power theorem. If F(Yₚ,ₘ) ≤ ms < mF(X) for nonzero approximants, the rank fractions sₚ,ₘ/r^m are at most exp(m(s−F(X))/distance). Divide by m r^m, weight by log p and sum over a fixed finite set. The resulting A₁ bound is at most (log d)/r ≤ log(‖X‖₂/√r). This proposed refinement still needs formalization. For d=1, any approximant at positive depth has rank at least r^m. A useful test matrix has rows (1,0,0) and (0,12,18). Its nonzero maximal minors are 12 and 18 up to sign. Their gcd is 6, yet the minimizing minors for 2 and 3 differ. [SmithPower](../src/Arithmetic/SmithPower.agda) concerns ordinary matrix powers.
4. The same minor lemma applies to any fixed flattening. For Arithmetic Theorem 2.1 the matrix must first be corrected for a small error, denominators cleared and enough rank retained. [Smith.adelic-comparison](../src/Arithmetic/AdelicComparison.agda) instead takes a selected minor and bounded valuation data splitting the Smith weight. Its cleared finite inequality concerns a different local quantity.

## Research questions

Status follows the cited versions. “Open” records the scope reported there. None of the following general implications is an Agda theorem.

### R1. Does modular restriction imply ordinary asymptotic restriction?

[Eto, Definitions 4.1–4.2, Theorem 4.3, Proposition 4.6 and Question 4.7](https://hexagonmath.org/pdf/2612.04265v1#page=15). Fix rational S,T with the same nonempty leg set, T ≠ 0. Ordinary S ≲ T asks for exact restrictions of S^⊗n from exp(o(n)) copies of T^⊗n. Modular S ≼ᴹ T allows, for every ε > 0 and integer c ≥ 1, at most 2^(εn) copies and dyadic maps of height ≤ Kn for all sufficiently large n. K and the threshold may depend on ε,c. The residual is a sum of an entrywise multiple of 2^(cn) in ℤ and an error of magnitude ≤ 2^(−cn) per entry.

* **Known.** Ordinary implies modular. The converse holds for two legs by matrix rank and Arithmetic Lemma 5.2. For three or more legs it is open. By Strassen duality (Eto Theorem 2.10) it asks whether **every** rational spectral point respects modular restriction. Checking finitely many cuts, or just planar flats, does not give that direction.
* **A different equivalence.** Alpöge’s unrestricted-growth relation ≼ᴬ tests every real θ. For each η > 0, C ≥ 1 and all sufficiently large n uniformly in θ, approximate θS^⊗n modulo integer tensors to exp(−Cn) by ≤ exp(ηn) sign restrictions of T^⊗n weighted by 2^(−h), h ≥ 0. It implies ≼ᴹ. The reverse holds for dyadic S and integral T, hence for integral pairs. Under Eto’s literal rational definition S=1, T=1/2 on two one-letter legs satisfies ≼ᴹ by scaling by 2ⁿ. Every sign sum tends to zero at η < log 2, so θ=1/2 refutes ≼ᴬ. Arithmetic §5.1 extends via representatives. Keep these domains explicit.
* **Constructive steps.** Prove the block sum of local maps and absorption of a scalar on one leg once for interpolation and Theorem 4.3 (E1–E2). Bound sign outputs by the entrywise ℓ₁ norm and expand dyadics into signed bits (E3–E4). The reverse conversion costs ≤ m·cn·(2Kn+1)^d terms for m copies and d legs. Integral T absorbs nonnegative powers modulo ℤ. Start with a supplied dyadic approximation to θ. Uniform real approximation, tail truncation in the other direction and growth estimates remain.
* **Test.** Consider products of independent wires on a common matching. Rank necessity follows by grouping across a cut crossing only that wire, subject to transport of modular witnesses. Coordinate projections give exact sufficiency. Try cycles next, where this isolation by cuts fails. A counterexample needs scalable modular witnesses plus a separating ordinary spectral point. Exhausting a bounded search cannot establish one.

### R2. Do geometric axioms force arithmetic estimates?

[Eto, Problems 8.1 and 8.2](https://hexagonmath.org/pdf/2612.04265v1#page=37) separate two questions. Does every homogeneous flat belong to A₁ or A₂ below, in particular the functional constructed in Euclidean Theorem 1.1? Is every flat monotone for ≼ᴹ on nonzero integral tensors? Both are open in the cited account. R1 would give modularity by Theorem 3.5. A general implication between modularity and the estimates is unknown.

* **Boundary.** The Crofton integral of log cut rank is a homogeneous, motion-invariant preflat. It fails the sum law and joint convexity. It satisfies the numerical A₂ inequality and the one-modulus bound, yet fails A₁ with two independent primes ([Proposition 6.2 and Appendix B.4](https://hexagonmath.org/pdf/2612.04265v1#page=28)). Thus geometry without the sum law is insufficient for A₁. This example lies outside G. Even the necessity of the sum law for any particular successful construction requires a separate argument.
* **Finite test.** Reproduce the three singleton ranks at the equilateral triangle for Eto’s n=10 tensors X=3⁸S+2⁸T. The singleton ranks are (10,19,10). Verify the truncation bounds at depths 8⌈4m/5⌉ for p=2,3. The strict comparison is 6³² > 68170⁵ with ‖X‖₁=68170. The unbounded-power estimate needs the weighted binomial tail. Arbitrary finite direction samples do not normalize all wires.
* **Next positive case.** Start with the two-site theorem. At positive width, [Eto Lemma 6.3](https://hexagonmath.org/pdf/2612.04265v1#page=29) already reduces A₁ for flats to a **single composite modulus**. With CRT selectors eₚ form Z=Σₚ eₚYₚ,ₘ. Scalar invariance and subadditivity give R(Z) ≤ |P| exp(ms/w). Absorb the fixed factor by increasing s slightly below F(X). Prove the finite sum bound separately from [CRT height bounds](../src/Arithmetic/CRTBudget.agda). The unresolved step is a one-modulus estimate for general flats. Crofton lacks the sum bound.

### R3. Which estimates agree for the same functional?

Fix F ∈ G throughout. Use [Eto, Definition 5.2, Theorems 5.8–5.12 and Proposition 6.1](https://hexagonmath.org/pdf/2612.04265v1#page=20).

* **A₂.** At positive width, for a fixed prime p, every format, X ≡ B mod pᴶ integral, J ≥ 1 and 1 ≤ ‖X‖₂ < pᴶ, put δ = 1−log ‖X‖₂/(J log p) and u = R(B)/R(X). Require 2δ ≤ 1+3u.
* **A₁.** For every nonzero integral X, finite prime set P and s < F(X), take any infinite subsequence of powers m admitting Yₚ,ₘ ≡ X^⊗m mod p^bₚ,ₘ with F(Yₚ,ₘ) ≤ ms for each nonzero Yₚ,ₘ. Require limsup Σₚ bₚ,ₘ log p / m ≤ log ‖X‖₁ along those powers.
* **Alpöge’s estimate.** For every ϑ > 0 choose C uniformly. Place X in the unit disc with support box of log size ≤ N, N ≥ 1. Allow any real s and a fixed exponential entry bound exp(hm) on the approximants. With the same congruences and value bounds infinitely often and ∏ₚ p^bₚ,ₘ ≥ ‖X^⊗m‖∞ exp(CNm), conclude F(X) ≤ max(s,0)+ϑN.

Theorem 5.9 reduces the distinguished-member requirement of a Liouville family to this single homogeneous F. Given the estimate, the singleton {F} is closed with F minimal and its envelope equals F. The reverse uses the external family estimate in Theorem 5.8, specialized from [Alpöge, Anonymous and Claude, project-zeros](https://math.mit.edu/~drew/alpoge-anon-claude/). Under that input the strong version takes C=2 and gives F(X) ≤ s for arbitrary placements and N > 0. Use a single estimate as a parameter for downstream arguments. This supplies neither existence nor a new proof of the family estimate.

With those dependencies, **A₂ ⊆ A₁ = AAlp**. A₁ ⇒ A₂ remains open in Eto. The inclusion uses [Rodgers, Theorem 2.2](https://doi.org/10.5281/zenodo.25228539) as reported by Eto. His [discussion of Theorem 3.3](https://hexagonmath.org/pdf/2612.04265v1#page=25) relates A₂ to a stronger adelic extension over some totally imaginary field. Keep three targets distinct.

* [Adelic comparison for tensors and Hodge filtrations, Theorem A.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf) supplies the input excerpted in Eto Theorem 5.12. Choose H over the algebraic closure before the field L and scale λ > 0. For finite places take suprema Bᵥ over admissible local prices bounded by H + λ log ‖·‖ᵥ. Require Σfinite nᵥ(H−Bᵥ) ≤ λ Σinfinite nᵥ log ‖T‖ᵥ for every nonzero T over L. The implication from this excerpt alone to Rodgers’ criterion is unverified.
* [Simultaneous adelic comparison, Theorem 1.3](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf) chooses laws per prime across scales. Existence does not identify a prescribed F with that H restricted to ℚ.
* Arithmetic Theorem 1.1 uses a pointwise supremum over complex systems for a two-error bound. It cannot simply be substituted for an estimate at fixed F.

**Test and obstruction.** Two sites give u ≥ δ and the stronger ℓ₂ version of A₁. Test diagonal matrices with distinct valuation profiles using the finite comparison above. For higher arity one needs to pass from asymptotic losses to a uniform single-power inequality. The naive norm conversion ‖X‖₁ ≤ √(support size) ‖X‖₂ loses an exponential factor on powers. Track that factor before proposing an amplification argument.

### R4. Can one certificate replace a maximal minor?

This is a proposed extension of Eto Proposition 5.1, with no general equivalence claimed. A fixed cut already has minors in every arity. The missing step is to detect a drop in a placed value that need not lower the rank of one common cut.

A finite target is an integral homogeneous polynomial P of degree D with P(X) ≠ 0 and all coefficients of total degree < eₚ in P(Bₚ+Z) zero. For X ≡ Bₚ mod p^bₚ, substitution gives p^(bₚ eₚ) dividing P(X). Prime combination and the triangle inequality give

    ∏ₚ p^(bₚ eₚ) ≤ |P(X)| ≤ ‖coeff(P)‖₁ ‖X‖∞^D.

Use coefficients of the translated polynomial to avoid factorial division in small characteristic. Test determinants first, then products of flattening minors for different cuts. A product can witness several drops but its degree also adds. For example, take X = 3(e₀ ⊗ I₂) + 2(I₂ ⊗ e₀) on three binary legs. Modulo 2 and 3 the first and last singleton ranks respectively drop to one while the other two stay two. X has all three ranks two over ℚ. No one cut records both losses. This does not refute a multipartite theorem.

For a genuine A₁ application to X^⊗m, find a polynomial nonzero there with high vanishing order on **each** relevant low-value locus, with eₚ/D approaching one and log coefficient cost o(mD) for this crude upper bound, or replace it by a sharper norm estimate. Fixed-format separation alone gives no such control. Formalize substitution, divisibility and finite products first. Existence with these quantitative bounds is research.

## Euclidean geometry

* [ ] [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf)
  - [ ] Flattening rank as a spectral point (§2)
    - [x] [Local restriction witnesses](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Restriction.agda) and [transport of cut factorizations](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/CutRank.agda) by `factor-mono`
    - [ ] For a fixed nontrivial cut over a finite field, prove that a factorization through r coordinates exists exactly when the flattened matrix has rank at most r. Extend the indexing used in [CrossingRank](../src/Arithmetic/CrossingRank.agda) to arbitrary shapes.
    - [ ] Relate [partywise products and direct sums](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Legwise.agda) to Kronecker products and block diagonals. Reindex product coordinates and remove the zero rows and columns from mixed summand choices. Apply `Tensor.CutSpectrum.rank-diag` and `KroneckerRank.kronecker-rank`.
    - [ ] Prove strict comparison over **all** spectral points and transfer of joint spectral values across field extensions (Lemmas 2.2–2.3). A fixed cut gives necessary tests for restriction.
  - [ ] Integral crossing decompositions (§§3–4)
    - [x] [Two transverse cuts and their ordinary sum](../src/Arithmetic/Crossing.agda) with [finite-field rank bounds](../src/Arithmetic/CrossingRank.agda) on the respective cuts
    - [x] [Exterior bases](../src/Arithmetic/FermionBasis.agda), [creation and annihilation identities](../src/Arithmetic/FermionOperators.agda) and [factorization through adjacent grades](../src/Arithmetic/FermionCrossing.agda) (3.2)
    - [x] [Assembly of channels indexed by blocks and multiplier terms](../src/Arithmetic/FermionChannels.agda)
    - [ ] Expand normal products by partial matchings. Prove the pole and residual weight identity needed by `FermionPoleBudget`, then identify the signed sum over full matchings with the determinant in (4.1).
    - [ ] Use `FermionLabel.basis↔increasing` to reindex the sum in `FermionPascal.inverse`. Combine the fixed-degree inverses into one left inverse on nonempty energy-bounded labels.
    - [ ] Prove the energy shift of each field coefficient. Apply `FermionShiftBounds` to restrict the two intermediate sums, assemble the channels and remove the pairing with `CrossingInverse`.
    - [ ] Transport the integral identity to each field using [preservation of finite sums under coefficient maps](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Tensor/Naturality.agda). Derive the shifted rank exponents separately from state-count asymptotics (Theorem 4.1).
  - [ ] Geometry of spectral prices (§§2–6)
    - [x] [Conditional bounds for natural-number charges](../src/Arithmetic/TensorCharge.agda) and [finite kernel composition](../src/Arithmetic/CrossingCharge.agda)
    - [ ] Prove that wire contraction is a local restriction. Use product prices and binary wire normalization to derive the triangle inequality.
    - [ ] Derive geodesic extension and joint convexity of placement. Combine these with shifted crossing and norm rigidity to prove the squared midpoint inequality and CAT(0) curvature for complete geodesic spectral spaces (Theorem 4.3).
    - [ ] Derive submodularity for intersecting site sets from the copying bound (Proposition 5.2). Use progression-free sets to restrict three triangle wires to a large diagonal.
    - [ ] For the rational plane use the [preflat proof](#which-proofs-can-be-shortened). For the general route prove the projected triangle identity. Combine normalized averaging, convex-hull invariance and approximation by triangle support functions to obtain mean width on spectral flats (Theorem 5.3).
    - [ ] Combine the shifted upper bound with a lower bound from a spectral plane supplied by Theorem 1.2 to obtain the sharp common crossing exponent (Corollary 6.2).
  - [ ] Existence of spectral flats and Euclidean prices (§§7–16)
    - [ ] Extend [exact substitution under contraction](../src/Arithmetic/WireRewrite.agda) to a bound on approximation gaps (Lemma 8.2). Under a maximal flat dimension, derive routing and approximation of tagged permutations.
    - [ ] Convert a squared-distance inequality valid at every spectral point into a wire expansion for a fixed motif (Theorem 12.1). Combine [selector consistency](../src/Arithmetic/ConnectedSelector.agda), [diagonal summation](../src/Arithmetic/SelectorCount.agda), [width grouping](../src/Arithmetic/WidthBuckets.agda) and [payload splitting](../src/Arithmetic/PayloadSplit.agda) to realize the resulting branch sum on a connected supply graph.
    - [ ] Combine port graphs and the six-party energy saving with motif conversion to prove iterated network compression (§13).
    - [ ] Combine descent, grid reuse and simulation to rule out a maximal flat dimension over finite fields (§§14–16).
    - [ ] Transfer flat existence to every field and construct isometry-invariant prices on real Hilbert spaces (Theorems 1.2, 6.1 and 1.1).

## Arithmetic geometry

* [ ] [Arithmetic tensor geometry](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf)
  - [ ] Rank across one cut under a norm error and a divisible error (§2)
    - [x] [Integer matrix decompositions and decidable relative error tests](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/TwoError.agda), with [squared Frobenius norms of Kronecker products and powers](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Frobenius.agda)
    - [x] [Lower bound on residual energy](https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/Retention.agda) given a scaled kernel projector satisfying the diagonal and trace equations
    - [ ] Decompose the flattening of a product of shared labels into disjoint identity blocks after removing zero rows and columns. Select a block with small relative error and construct its kernel projector.
    - [ ] Use a nonzero minor from [rational determinantal rank](../src/Arithmetic/RationalRank.agda). Bound its absolute value below by divisibility and above by the Frobenius norm to obtain Theorem 2.1.
  - [ ] From ordinary to modular spectral points (§§3–5)
    - [ ] Reuse ordinary spectral comparison, scalar extension and the curvature argument based on the fermionic crossing above. Extend the shared-label formula from whole Euclidean flats to convex regions (Theorem 4.2).
    - [ ] Prove that dyadic approximation defines a semiring preorder. Track denominator loss and growth of the small error under local maps using [integer height bounds](../src/Arithmetic/HeightCalculus.agda).
    - [ ] Characterize this preorder by weak inequalities at every modular spectral point (Lemma 5.3). Show that comparison in any even radix implies binary comparison.
    - [ ] Preserve modular monotonicity when inserting points on segments and passing to a complete geodesic extension. Derive a uniform cube obstruction if the next flat dimension is missing.
  - [ ] Two-error bounds and existence of modular flats (§§6–15)
    - [ ] Assuming a modular k-flat, pass from high-precision approximations to modular comparison. Use boundary flux and wire tests to bound the cost of approximating shared labels (Theorems 6.1 and 8.1).
    - [ ] Derive the correlation bound by averaging signs and permutations of shared labels (Theorem 8.3).
    - [ ] Extend [exact wire substitution](../src/Arithmetic/WireRewrite.agda) to dyadic templates. Group small corrections before expanding divisible terms, whose magnitudes can be arbitrarily large (Corollary 5.11 and Lemma 9.2).
    - [ ] Under cube exclusion, combine compression, tagged routing and descent to contradict the lower bound in the current dimension. Conclude that modular flats exist in every finite dimension (Theorem 5.8).
    - [ ] Extend the modular plane’s ordinary rational evaluations to complex tensors. Combine the flat diagonal law and the two-error bound to obtain Theorem 1.1 and its per-copy consequence.
  - [ ] Arithmetic transfer and circuit bounds (§§16–17)
    - [ ] Derive the single-cut transfer bounds from Theorem 2.1 using trace integrality, rounding and place constraints (Theorem 16.5 and Corollary 16.8).
    - [ ] Prove the number-field covering estimate and archimedean transfer. For finite-prime transfer, supplement [exact interpolation](../src/Arithmetic/VandermondeInverse.agda) with coefficient bounds on sets of positive measure (Theorems 16.4 and 16.7).
    - [ ] Construct polynomial certificates for two-phase circuits under the controller, follower and approximation hypotheses of Lemma 17.1.
  - [ ] Gaussian cut formula for abelian codes (Appendix A)
    - [x] [Subgroup cut rank over finite fields](../src/Group/SubgroupRank.agda) and [factorization of successive observation counts](../src/Group/SuccessiveObservationsChain.agda)
    - [ ] Construct digits readable from individual symbols and a decoder for feasible prefixes. Use [summation by parts](../src/Finite/Abel.agda) to relate projection order to cut weights, then prove the Gaussian formula by extrusion and averaging.
  - [ ] Scored exterior powers (Appendix B)
    - [ ] Use the [fixed-degree subset basis](../src/Arithmetic/FermionBasis.agda) to group determinant columns by color. Track the permutation sign when splitting a sector into two blocks and prove the finite-length estimate.
    - [ ] Prove span invariance at equal position and score, then submodularity for lists whose common inputs span the ambient space. Lift the scalar support formula to the expected maximum over column bases (Theorem B.1).

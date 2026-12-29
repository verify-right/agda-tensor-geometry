
## G2 polynomial block (open sub-lemmas)
Done (branch g2-polynomial-block, on develop): fixed-overhead absorption, catalytic sums of lists, exponent support counting.
Done also: coefficient aggregation (Arithmetic.FibreAggregation.aggregate), rational-power comparison (Arithmetic.RationalPowerOrder), block tolerance and iteration (Arithmetic.BlockTolerance).
Done 29 Dec (merged): (c2) Algebra.MultinomialTheorem (multinomial-theorem, comps-length); (c1) Arithmetic.MonomialCatalyst (premise-product, power-comparison, monomial-catalytic: monomial premises with coefficients + CatalyticMonomialComplete.MultiplierCert give Cat (a X^u) (b X^v) once B a^(m+1) >= A b^(m+1)); (c3) Arithmetic.PolynomialBlock.poly-block (per-term Cat to y gives Cat (P^n) (L y), L <= (n+1)^s).
Done 29 Dec: Arithmetic.PolynomialBlockTheorem (polynomial-block, cat-choice, block-length, count-bound): item (i) as an explicit hypothesis record TermChoice (certificate from catalytic-dichotomy, coefficient inequality for the premise-product A,B); (iv) block-length. Still missing: (a) deriving TermChoice for each count vector from the rule list (choose u,v from the dichotomy case split on the target monomials, show B a^(m+1) >= A b^(m+1) by the rational-power comparison on coefficients); (b) the tensor-class instance (ii). Earlier list, for reference:
Missing (final assembly only): (i) the per-term hypothesis for the terms of P^n: a map from each count vector c to a monomial premise a X^u >= b X^v against the Q-side, i.e. choice of u,v,a,b and the coefficient inequality B a^(m+1) >= A b^(m+1), where A,B are the products of rule coefficients; (ii) instantiation of the semiring (tensor classes with NZ) -- same as G1 missing lemma 1; (iii) grouping equal exponents via FibreAggregation.aggregate (optional: poly-block already sums over all count vectors, L <= (n+1)^s, so the monomial count L from BlockTolerance applies directly); (iv) turning L y into the asymptotic statement with BlockTolerance.block-tolerance (needs R, Q^n bookkeeping).

## G1 finite feasibility (pin extension), 2026-12-29

Done: Arithmetic.FarkasRobust (farkas-robust, exact-of-approx), the Farkas gap step of R12-GLN-CAMPAIGN section 3.
Hypothesis check: the Agda restriction calculus (Tensor.MonomialRestriction, CutRestrictionSemiring) is exact one-copy
rank restriction with integer catalysts; it has no asymptotic restriction with rational slack, no cost monoid (class, log price),
no impliedBounds. The abstract cost-relation hypotheses (upward closure, addition, root rule C(nx,nr) => C(x,r), finite rules
valid for all catalysts) are NOT instantiated by any existing Agda object.
Missing lemma 1 (instantiation): an Agda asymptotic restriction preorder on tensor classes with rational prices satisfying
the root rule. Catalytic monomial preorder (Arithmetic.CatalyticMonomial) gives the monomial fragment only.
Missing lemma 2 (abstract): saturation H(x,r) = forall delta>0, not not C(x,r+delta) preserves the laws, and the P-saturation
by na (common-catalyst synchronisation, section 3 bullets) preserves pinning. Not started; needs a formal CostRelation record
over a commutative monoid with a not-not layer and rational bisection.
Lean hint (LEAN-NEWS): openai_math SpectralPoint.exists_extension_matching_of_rank needs the contraction estimates
`upper` and `balanced` as hypotheses; it is a different (wire extension) setting, not a source for the pin step.

## Shared G1/G2 blocker: asymptotic restriction interface (branch asymptotic-restriction, merged to develop 29 Dec)
Interface layers and status (sources: Strassen 1988 §2; Christandl-Vrana-Zuiddam, universal points; Fritz, Abstract Vergleichsstellensatz Thm 7.15):
1. Finite restriction: Strassen preorder `Algebra.StrassenPreorder.IsStrassenPreorder` on a commutative semiring; instance `Tensor.CutRestrictionSemiring.isStrassenPreorder` (matrix classes, rank = ℕ, so the instance is degenerate).
2. Catalytic order: `Algebra.CatalyticOrder` (Monotone, Cat), now instantiated by the flipped Strassen preorder (`Algebra.AsymptoticCatalytic.monotone`). Root rule for Cat: `Algebra.CatalyticSum.root` (already proved; this is C(nx,nr) => C(x,r) in the catalytic sense).
3. Asymptotic comparison `Algebra.AsymptoticComparison.AsymptoticLe` (refl, trans). New: `Algebra.SubexponentialConstant.subexp-const` (constants are subexponential; Bernoulli), `Algebra.AsymptoticCatalytic.catalytic-asymptotic` (y k ≲ x k with 1 ≲ k ≲ ⟨N⟩ gives AsymptoticLe y x, constant factor N+1), `asymptotic-mul` (compatible with products).
The NZ predicate of PolynomialBlockTheorem is instantiated by "1 ≲ k" (Strassen: nonzero classes satisfy 1 ≲ k); catalytic-asymptotic needs exactly this plus boundedness (given by IsStrassenPreorder.bounded).
Missing (mathematics available, formalization open):
- asymptotic root rule: AsymptoticLe (a^m) (b^m), 1 ≲ b => AsymptoticLe a b. Needs Subexp (n ↦ f(⌊n/m⌋)·C): apply Subexp f at K = k^m (K+1 ≤ (k+1)^m), then absorb the constant C (subexp-const) with subexp-mul. Not started.
- asymptotic compatibility with +: (a+a')^n = Σ C(n,i) a^i a'^(n-i) ≲ F(n)(b+b')^n with F(n) = max_i f(i)g(n-i); needs Subexp of a max over i ≤ n (uses Algebra.MultinomialTheorem). Not started.
- rational prices (Missing lemma 1/2 above): no cost monoid over the preorder; the not-not saturation H(x,r) is not formalized. The matrix instance cannot test it (rank collapses everything to ℕ); a non-degenerate instance needs a tensor-class semiring with flattening ranks as only monotone homomorphisms.
- G2d (a): TermChoice from the rule list (coefficient inequality) still open; it depends only on the per-term rational-power comparison, not on the asymptotic layer.
Finite evaluations suffice for pin-extension steps that only use Cat/AsymptoticLe at fixed n (all lemmas above are finite-n); a global functional is needed only for the Vergleichsstellensatz direction, not formalized.

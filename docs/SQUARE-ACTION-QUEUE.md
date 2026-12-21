# Five-site action · coordinator handoff

[Eto, The Integers We Thought We Knew, Theorem 7.8, pp. 33–34](https://hexagonmath.org/pdf/2612.04265v1#page=33)

The target is the `action` argument of [SquarePowerRestriction.Five](../src/Arithmetic/SquarePowerRestriction.agda). [SquareNodePolynomial.Expanded.leading](../src/Arithmetic/SquareNodePolynomial.agda) now proves the leading term of the **expanded matched polynomial**. The remaining equality identifies it with the result of acting by five matrices. Each worker owns the named module and its example under `src/Arithmetic/`. Check existing declarations before starting. The coordinator owns the theorem index.

## Shared conventions

Use the order a, a′, b, b′, O. Set q = suc n, L = length as for a separated node list as. The rational instance uses [SquareNodeWeights](../src/Arithmetic/SquareNodeWeights.agda) with L = 4n+1. Use Fin.combine with the outer index first and remQuot for decoding. The four input dimensions are q·L and O has dimension L·L. Outputs are q·q on each vertex and 1 at O. A vertex index (h,i) maps to (h,v). The two output EPR pairs join a to a′ and b to b′. The auxiliary star in StarRestriction has a different leg order.

Use a commutative ring R for list polynomials. Write M(c,d) for SquareCentrePolynomial.monomial c d, and use polynomial setoid equality. Work with w : Weight (ℕ × ℕ) for the filtered expansion. Restrict its two functions to Fin q by toℕ. Use the same restriction for C and its entrywise inverse. Use n = 0 for small computational checks and a two-letter case for mismatches. Keep large list expressions abstract until the final application.

## Independent starts

| Module | Effort | Acceptance criterion |
|---|---|---|
| SquareFiniteWeight | Easy | Given q, C and D with CᵢⱼDᵢⱼ = 1, construct w by decidable bounds, using 1 outside the square. Prove agreement for both functions on Fin q. Include q = 0. |
| SquarePairedTarget | Easy | Define U on the output shape as the product of two identity entries on Fin (q·q). Prove the decoded formula with four deltas via SquareWireDelta.I-combine, vanishing on either primary mismatch, and an entry 1 for q positive. |
| SquareDeltaFin | Easy | Relate SquareLeadingTerm.Leading.δ (toℕ i) (toℕ j) to Matrix.Base.I i j using injectivity and SquareStar.I-diag/I-off. Include both equal and unequal examples. |
| SquareSupplyTensor | Easy | Define the five-leg input S by decoding indices into SquareWireSupply.supply-entry. Prove its combine equation, the matched entry C(h,k) for shared node labels and primary labels, and zero on either primary mismatch. |
| SquareMonomialProduct | Medium | Prove M(a,r)·M(b,s) ≈ₚ M(ab,r+s) at every coefficient via SquareMonomialShift.below/carry and monomial-hit/miss. Include zero coefficients and unequal list lengths. |
| SquareVertexMaps | Medium | Define A,A′ as actual polynomial matrices, masking the primary label by equality. On matching labels use the two amplitudes and degrees in SquareMonomials.Diagonal, with ω from SquareFilterSum.Nodes and the same lookup convention. Prove decoded hit and miss for both. Reuse these matrices for B,B′. |
| SquareCentreMap | Easy | Define the polynomial 1 by L·L matrix at O. At (i,j) its entry is Centre.centrePoly for the restricted w and node values i,j. Prove the decoded formula and degree bound by SquareCentrePolynomial.Centre.degree-bound. |
| SquareNodePowers | Medium | Bridge VandermondeInverse.pw to the semiring power used in Centre.amplitude. Prove that the node part of a paired vertex times node^g equals the factor in SquareFilterSum.Nodes using EqualitySelector.pw-+. |
| SquareSumAction | Medium | For any commutative semiring, prove that the sum over a combined index (h,i) with a delta selecting h₀ reduces to the node sum at h₀. Allow an arbitrary dependent summand f h i. Use Matrix.Kronecker.sum-combine and Matrix.Base.delta-left. |
| SquareNodeDegree | Easy | Show that the four vertex exponents plus g² and g′² from Centre.deg equal SquareFilterExponent.square-exponent. Match the actual truncated subtractions and convert natural powers to products. |

## Second wave

| Module | Needs | Acceptance criterion |
|---|---|---|
| SquareTargetLead | PairedTarget, DeltaFin | On a matched decoded output transport Expanded.leading to Lead at the actual U entry. Supply h≤n and the other bounds from Fin q. Use separate hypotheses for the node count and centre index. |
| SquarePolynomialMaps | VertexMaps, CentreMap | Assemble Tensor.Finite.Maps over the polynomial semiring in the agreed order. Expose a decoded entry theorem for each leg, with no price or Lead assumptions. |
| SquareTermProduct | MonomialProduct, NodePowers, NodeDegree, VertexMaps | At fixed matching labels and i,j,g,g′, multiply constant C(h,k), the four vertex polynomials and the single centre monomial. Prove equality with Expanded.term i j (toℕ g) (toℕ g′). Include each node weight once. |
| SquareNodeBlock | TermProduct, CentreMap | Distribute the paired product over the centre double sum and identify Expanded.at-nodes. Reuse CoefficientSum.psum. Prove distribution only if absent. |
| SquareTargetAlive | PairedTarget | Feed the witnessed entry 1 to NonzeroTensorPower.Powers.powered under explicit 1 ≉ 0 and zero-product splitting. Derive nonzero positive powers for the concrete U. |
| SquareSupplyRestriction | SupplyTensor, SumAction | Turn SquareWireSupply.supply into Tensor.Restriction.Restricts from the four independent wire labels at O to S. Keep identity matrices on the vertices. Use the actual Fin index order, explicitly permuting sums where necessary. |
| SquareRationalInputs | FiniteWeight | Instantiate the finite weight and node assumptions over ℚ for arbitrary q = suc n and nonzero entries. Reuse SquareNodeWeights, its length theorem and existing rational inverses. |

## Reserved for Codex

I will prove the contraction of the actual five-leg action to the double node sum, including all mismatches, in SquareActionCollapse and SquareActionLead. The inputs are PolynomialMaps, SupplyTensor, SumAction, NodeBlock and TargetLead. The price comparison still needs transport to placed tensors and wire pricing. Keep those assumptions separate. Do not discharge any row by taking its conclusion as a field.

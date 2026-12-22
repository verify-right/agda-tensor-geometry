# Five-site action · coordinator handoff

[Eto, The Integers We Thought We Knew, Theorem 7.8, pp. 33–34](https://hexagonmath.org/pdf/2612.04265v1#page=33)

The target is the `action` argument of [SquarePowerRestriction.Five](../src/Arithmetic/SquarePowerRestriction.agda). [SquareNodePolynomial.Expanded.leading](../src/Arithmetic/SquareNodePolynomial.agda) now proves the leading term of the **expanded matched polynomial**. The remaining equality identifies it with the result of acting by five matrices. Each worker owns the named module and its example under `src/Arithmetic/`. Check existing declarations before starting. The coordinator owns the theorem index.

## Shared conventions

Use the order a, a′, b, b′, O. Set q = suc n, L = length as for a separated node list as. The rational instance uses [SquareNodeWeights](../src/Arithmetic/SquareNodeWeights.agda) with L = 4n+1. Use Fin.combine with the outer index first and remQuot for decoding. The four input dimensions are q·L and O has dimension L·L. Outputs are q·q on each vertex and 1 at O. A vertex index (h,i) maps to (h,v). The two output EPR pairs join a to a′ and b to b′. The auxiliary star in StarRestriction has a different leg order.

Use a commutative ring R for list polynomials. Write M(c,d) for SquareCentrePolynomial.monomial c d, and use polynomial setoid equality. Work with w : Weight (ℕ × ℕ) for the filtered expansion. Restrict its two functions to Fin q by toℕ. Use the same restriction for C and its entrywise inverse. Use n = 0 for small computational checks and a two-letter case for mismatches. Keep large list expressions abstract until the final application.

## Input specifications (implemented)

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

## Next proofs

Start at f35f88f or a descendant. The preceding tables specify interfaces. Only SquareNodeBlock still needs implementation from those tables. Check the [six separate commits](THEOREM-INDEX.md#polynomial-charges-diagonal-shifts-and-shared-label-fusion) before dispatch. Grok should combine 09c9acf, fd399a0, 6bc46e2, 17488f9, b866290 and 35fcdb6 on a review branch, skipping any already present. Check their examples together. Keep the shared index edits with the coordinator.

### Grok · finite square calculation

Each row owns its module and matching Example under src/Arithmetic. Start independent rows on the base. Use the combined branch for rows requiring a separate commit. Search for reusable lemmas first. If one already suffices, give its application to the next worker and skip the file.

| Module | Needs | Proof and small check |
|---|---|---|
| SquarePolySum | Base | Transport SymmetricPower.psum-mul and psum-cong to CoefficientSum.psum by induction equating the two sums if needed. Derive multiplication through two nested sums. Test an empty inner sum. |
| SquareNodeBlock | SquarePolySum, 35fcdb6 | Apply the preceding law to Centre.centrePoly, then summand≈term twice under sum congruence. Match Expanded.at-nodes with g outermost. Check n = 0. |
| SquareSupplyNodeOff | Base | From supply-entry prove zero when either pair of vertex node indices differs, for every centre index. Use transitivity through that centre and I-off. Check a mismatched second pair. |
| SquareCentreSelect | Base | For arbitrary F on Fin (L·L), sum F(o) times the four node deltas over o. Derive F(combine i j) when the pairs agree and zero otherwise. Reuse SquareWireSupply.select if its types fit. Test both outcomes. |
| SquareMaskedSum | Base | Generalize SquareSumAction.node-sum to any packed summand G with G(combine h i) zero for h ≠ h₀. Recover the sum of G(combine h₀ i) over i. Check L = 0. |
| SquareTargetZero | Base | Reuse SquareLeadingAction for the off-wire case where possible. Prove Lead d [] z given z ≈ 0, then apply to PairedTarget.U on a primary mismatch for any d. Check d = 0. |
| SquareMapRows | fd399a0, SquareMaskedSum | Reduce a vertex row acting on arbitrary polynomial data to the selected primary slice using hit and miss. Prove one generic lemma applicable to all four rows. Test a nonconstant slice. |

### Grok · copy count, independent of the square

| Module | Needs | Proof and small check |
|---|---|---|
| SlotCount | Base | Prove Tensor.Extraction.slots m t ≡ Probability.FixedWeight.choose (t + m) m by Pascal induction. Check m = 0, t = 0 and slots 4 6 = 210. |
| MapDegeneration | Base | In Powers factor the existing restrict proof through restrict-with taking slots (length ds) (k·h) ≤ budget. Use MapCoefficient.extract-with, transport length-map once and recover restrict by overhead. Preserve the old signature and check its clients. |
| BinomialPower | Both preceding rows | Instantiate restrict-with at the binomial count. Export the list-polynomial specialization through ListMapDegeneration if its private constants are needed. Check k = 0 and a one-leg map. |
| SquareBinomialPower | BinomialPower | Specialize to five legs with the same action premise as SquarePowerRestriction. At n = k = 1 check 210 slots versus the previous budget 2401. Neither number measures runtime. |

### Codex · hard proofs and next handoffs

1. **SquareActionCollapse.** Expand Tensor.Finite.act in its recursive order. At fixed four vertex indices eliminate the innermost O sum by SquareCentreSelect after lifting the scalar supply through the constant embedding. Apply SquareMapRows to each remaining sum. Primary mismatches give zero. In the matched case select the second node of each pair by its delta. The result is a double sum over i,j of the ordered vertex product times the centre polynomial and C(h,k). Keep reordering of the six polynomial factors in a separate lemma. This proof can proceed before SquareNodeBlock.
2. **SquareActionLead.** Use SquareNodeBlock and SquareTargetLead on matched outputs and SquareTargetZero elsewhere. Decode arbitrary outputs by remQuot, including the unique centre output. Hand the resulting unconditional action equality to Grok for the concrete restriction and preflat comparison. Placement, wire prices and alphabet growth remain separate obligations.
3. **Support-sensitive extraction.** Refine MapCoefficient.expand with a degree profile for each slot and prove that its map is the corresponding coefficient action. First prove that a single surviving slot gives a restriction with one copy. Then let Grok enumerate a supplied subset of slots, prove omitted actions vanish and reindex the sum. A leading term of the total action alone does not ensure a single surviving profile. Require positive arity and explicit vanishing evidence.

### Scope of the generalizations

[Perrone, definition of a square](https://arxiv.org/abs/2612.30931v1) groups a row over the fibres of the column map. For natural costs, a fibre of size r with each entry ≤ b has sum ≤ r·b, attained by a constant row. Folding the row (1,1) gives 2. Folding either row of the identity gives 1. A direct fibre bound already pays for the sum. Before defining general descent, test whether the same finite sum proof simplifies a second client beyond SquareMaskedSum. A scalar inequality alone supplies no tensor map.

Keep shape reindexing distinct from copying a tensor. A direct sum of tensors has mixed blocks, so a biproduct argument for individual legs needs a proof that mixed entries vanish. Retain the current shape witnesses and coefficient laws. Revisit semiring polynomial instances when a client needs them. Truncation at degree D only preserves coefficients through D, so powers need precision at least kh or an additional proof.

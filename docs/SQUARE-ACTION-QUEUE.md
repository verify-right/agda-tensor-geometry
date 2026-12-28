# Constructive tensor transformations · work queue

## Next proofs

The first target is [Eto, Theorem 7.8, pp. 33–34](https://hexagonmath.org/pdf/2612.04265v1#page=33). For a nonempty alphabet of size q and a rational q-by-q matrix C with no zero entries, prove that the placed weighted square has value 4 log q for every preflat. The [five-leg action](../src/Arithmetic/SquareActionLead.agda) supplies the algebraic degeneration. The main gap is deriving the two prices from the geometry of the sites.

Use [the theorem index](THEOREM-INDEX.md) for existing results and the [research roadmap](../README.md#roadmap) for the other proof routes. A1, A2 and A3 are on develop. Reconcile later commits before assigning work.

### Dispatch

* Start **S1, S2, T1, T2, B1, D1, G1, R1** independently. Assign **H1** to a research agent immediately. With fewer workers prioritize S, T and B. Refill from the dependency column as soon as a prerequisite checks.
* **E** means a local calculation or application, **M** a proof combining several interfaces, **H** a design or mathematical problem. Give E and M to workers. Give H to a research agent who can return a smaller proved lemma and exact residual signature if blocked.
* One coordinator owns integration, README, this queue and the theorem index. One worker owns each proposed module and its Example under src/Arithmetic unless named otherwise. Names denote intended files. Search sibling libraries and current branches first. If a theorem exists, send its application to the dependent worker and retire the row.
* Work from a common reviewed base in separate branches. Check affected examples and existing clients with Agda 2.9.0, --safe --without-K, under /tmp/agda-research.lock. Check exit status and interfaces. Verify the combined tree before handoff. Preserve dirty worktrees. Local commits only. Human review before integration into develop. No pushes, PRs or external messages.
* Each handoff gives the declaration, exact assumptions, base and tip, verification result and next unblocked rows. A proof taking its own target as an assumption fails review. Do not spend a worker on a renamed theorem, standalone record or numerical identity without a client.

### Integrated assignments

A1, A2 and A3 are on develop. Do not reassign them. Later rows that name them use these modules.

| ID | Develop | Output |
|---|---|---|
| A1 | `493c667` | `SquareRationalLead.At.leading` transfers the five-leg relation to the supplied rational matrix by `entry-agrees`. |
| A2 | `b8ba1d3` | `SquareConcretePreflat.Prices.At.compared` is `price U ≤ price (S C)` at `leading`. The price laws stay hypotheses. |
| A3 | `4e112d3` | `SquareSupplyPower.At.composed` composes `supply-restricts` with `At.restricted`. The legs stay a, a′, b, b′, O. |

SquareActionMatched and SquareNodeBlock both address the matched node sum. Do not dispatch another derivation. The same applies to the primary masks and centre selection. Reconcile overlaps only after checking signatures.

### In progress

S1 is on develop at `d326036`. `SquareCentrePacking.parts-pack` and `pack-parts` are the source-order bijection.

S2 is on develop at `928c68e`. T1 is on develop at `43a70b5`. T2 is on develop at `0e8afeb`. S6 is on develop at `b4891c3`. `At.bound` is `price U ≤ price (source C)` under the existing price hypotheses and one nonzero entry of `C`. After the new login the seven-day window is open. G1 is on develop at `45db5d9`. S4 is on develop at `19d2e42`. S3 is on develop at `57c4383`. H1 is on develop at `4e9c773`. `at-end-4` is the singleton-at-end price instance under `Adjoin.splice-price`. `relabel-price` and `merge-price` are types only. D1 is on develop at `cbd9b89`. S5 is on develop at `cb5eb0d`. `At.factors` and `At.assembles` are the two entry directions. T4 is on develop at `6f16559`. `At.reorder` is the centre-first to centre-last permutation, and `At.entry-centre` is the entry equality. The centre dimension is `size legs`, so no price follows. P1 is on develop at `0028700`. `singleton-at-O` is `at-end-4` on the four vertex legs of `U`, under `Adjoin`. The radial centre is not dimension 1. T3 is on develop at `1250a43`. `removeA` and `removeB` delete the unit factors, and `restricts-agrees` is the entry equality on `U`. D2 is on develop at `a221a5a`. `zero-head` and `zero-later` are the first leg and the next leg. `dim0-head` and `dim0-later` are the input dimension 0 at those positions. H3 is on develop at `6dcd96e`. `encode` and `decode` are inverse, and `expand-maps` selects the coefficient matrices. The total coefficient does not determine a profile. G2 is on develop at `d3c5b87`. `bound-lo` and `bound-hi` are the scalar bounds, and `dot-between` is the linear form. B1 is on develop at `bbf8226`. `restrict-with` takes any budget at least the slot count, and `restrict` is that call at `overhead`. R1 is on develop at `26a79c5`. `L · U`, `V · Rgt` and `X ≋ U · V` come from the invertible transformations. G3 is on develop at `bb60715`. `lower` and `upper` bound a nonempty hull, and `add` is the cons step. B2 is on develop at `66ed906`. `restrict-binomial` is `restrict-with` at `choose ((k·h) + length ds) (length ds)`. D3 is on develop at `b052efe`. `active-slot-sum` equates a sum with its injective image, including the empty selection. B3 is on develop at `42c716a`. `one` and `mul` are the exported constant laws, and `SquarePreflatBound` uses them. R2 is on develop at `6f4a84e`. `normal-price` transports `grouped` from `U · V` to the original matrix. D4 is on develop at `6904cf4`. `active-slot-restriction` uses `r` copies, including `r = 0`. G4 is on develop at `0c2f9db`. `hull-span` is the absolute endpoint difference, and `span-sum-eq` is the additive fold. B4 is on develop at `70165ee`. `At.restricted` is the binomial copy count on `SquareActionLead.At.leading`. `Five.restricted` is unchanged. At `n = k = 1` the counts are 210 and 2401. G5 is on develop at `591ce9e`. `label-price` is `δ K ≈ d p q`. `ExcessHypotheses` is not discharged. R6 is on develop at `f9d266f`. `rank-threshold-family` quantifies `rank-loss-threshold` over `0 < h < D` and `k ≥ D·a`. D5 is on develop at `2795390`. `profile-zero` sends an excluded profile to the zero tensor, and `pruned-restriction` uses a supplied injection. G6 is on develop at `929ab9d`. `hull-price` is `δ (Z ∪ C) ≈ δ Z`, and `sides-price` follows by `cut-union`. The reflection to `≡` stays an argument. R3 is on develop at `d1f2374`. Row scaling by the supplied inverses sends the rational diagonal to `block`, and `Q` is the identity. R4 is on develop at `0a8826f`. `smith-over-ℚ` transports `Result.equivalent` along `ι`. The divisibility chain is not transported. B5 is on develop at `ca9ee13`. `SquareSourceBinomial.At.composed` uses the binomial count. `copy-restricts` publishes the copy step, and `SquareSupplyPower.At.composed` is unchanged. R7 is on develop at `28bb487`. `witnessed-failure-excludes-approximants` is `All.lookup` at a supplied index. `budget-failure-excludes-approximants` contraposes `rank-threshold-family`. D6 is on develop at `49acc3f`. `unique-degree-restriction` is one copy of the profile named by the lower degrees. The coefficient does not determine a profile without those hypotheses. R5 is on develop at `f1871ee`. `Price.Of.rank-price` is the pivot count. `Normalized 2` and antisymmetry stay hypotheses. D7 is on develop at `b8e5b98`. `drop-constant-leg` keeps the degree-zero matrix by padding with `low`. The last leg is separate: positive degree acts by zero, and degree zero retains the constant. The remaining rows G7, R8 and P2–P4 wait on H4, H6 and the unproved wire law. P2–P4 wait on the unproved wire law and on `merge-price`.

| ID | Branch | Output |
|---|---|---|
| H1 | `atg-sq-price-transport` | `4e9c773`. Index splice is proved. `at-end-4` is the singleton-at-end instance of `splice-price`. Relabel and merge stay fields. |
| P1 | `atg-sq-singleton-price` | `0028700`. `singleton-at-O` is `at-end-4` at O. `splice-price` stays a field. The radial centre is not covered. |
| T3 | `atg-sq-pair-product` | `1250a43`. `section-transport` and `restricts-agrees`. Nonvanishing uses `1# ≉ 0#`. |
| T4 | `atg-sq-star-order` | `6f16559`. `At.pos` is `1,2,3,4,0`. `At.entry-centre` reads `SquareRadialStar.At.entry` through `move`. No price. |
| H3 | `atg-sq-degree-profile` | `6dcd96e`. `encode`/`decode` match `Fin (slots m t)`. `expand` is unchanged. A shared coefficient is not a unique profile. |
| S1 | `atg-sq-centre-packing` | `d326036`. Both `remQuot-combine` directions, checked at `L = 3`. |
| S2 | `atg-sq-supply-alive` | `928c68e`. `Alive.alive` is `¬ IsZero (S C)` from `At.matched` when `C h k ≉ 0#`. |
| T1 | `atg-sq-diagonal-pairs` | `43a70b5`. `transport-agrees` sends the legwise product of the two identity tensors to `U`. |
| S6 | `atg-sq-source-bound` | `b4891c3`. `At.bound` is `price U ≤ price (source C)` by `kept` at `supply-restricts`. The price laws stay hypotheses. |
| T2 | `atg-sq-diagonal-split` | `0e8afeb`. `split` is `U` at the packed q-letter indices, by `I-combine` twice. |
| G1 | `atg-sq-cut-sum` | `45db5d9`. `weighted-cut-sum` sums `Interval.width-add`. Touching weight 3 gives 15; a zero weight contributes 0. |
| G2 | `atg-sq-segment-extrema` | `d3c5b87`. A positive denominator and nonnegative weights keep the image between the endpoint projections. |
| D1 | `atg-sq-single-slot` | `cbd9b89`. `single-slot` restricts `T` to the degree-`h` coefficient when every other slot acts by zero. |
| D2 | `atg-sq-vanishing-leg` | `a221a5a`. A zero matrix, or an input dimension 0, at the first leg or the next leg makes `act` zero on every tensor. |
| S4 | `atg-sq-radial-star` | `19d2e42`. `At.entry` moves the four wire deltas’ centre from last to the first leg of `star`. |
| S5 | `atg-sq-source-product` | `cb5eb0d`. `At.factors` is the source entry as `T C` times the star. `At.assembles` is that equality at `At.index`. |
| S3 | `atg-sq-source-alive` | `57c4383`. `At.entry` is the source entry `C h k` at independent node labels and a matching centre. |

## Batch 1 · source and target tensors

Use vertex order a,a′,b,b′ followed by O. Put q = n+1 and L = 4n+1. The source of [supply-restricts](../src/Arithmetic/SquareSupplyRestriction.agda) has four dimensions qL and centre dimension ((L·L)·L)·L. Its image S has centre dimension L². The target U has four dimensions q² and a singleton centre. StarRestriction places its centre **first** and uses a recursive product ending in 1. Exhibit all index changes explicitly.

| ID | File · effort | Needs | Acceptance test |
|---|---|---|---|
| S1 | SquareCentrePacking · E | — | Pack four Fin L labels in the source order. Prove the four projections and repacking identity for arbitrary centre indices. Reuse remQuot-combine in both directions. Check unequal labels. |
| S2 | SquareSupplyAlive · E | — | For positive q,L and C h k apart from zero, exhibit a nonzero entry of S from matched. Supply precisely the nonzero witness required by kept. |
| S3 | SquareSourceAlive · E | S1 | Exhibit a nonzero source entry using independent node labels and matching centre coordinates. Use only a single nonzero coefficient. |
| S4 | SquareRadialStar · M | S1 | Relate the product of four source deltas to StarRestriction.star on four L-legs. Give the centre bijection and the entry equality after moving the first leg to the last. |
| S5 | SquareSourceProduct · M | S4 | Factor source C as the legwise product of square C extended at O and the radial star. Exhibit Zip and reindexing at O, including 1·d. Check q and L unequal. |
| S6 | SquareSourceBound · M | A1,A2,S2 | Transport the concrete comparison through supply-restricts using kept. Obtain price U ≤ price (source C) in one five-site context. No source factorization or wire law is needed. |
| T1 | SquareDiagonalPairs · E | — | Express U as two disjoint identity tensors on Fin (q·q), extended by a singleton at O. Prove the entry equation in the product representation consumed by T3. |
| T2 | SquareDiagonalSplit · E | — | Use I-combine to identify U with two copies of the q-letter paired target under the legwise product. Supply the singleton index transport. Check an off-diagonal secondary label. |
| T3 | SquarePairProduct · M | T1 | Construct the two five-leg factors with inactive dimensions 1. Supply the maps removing q²·1 and 1·q², prove both restriction directions and nonvanishing for q positive. |
| T4 | SquareStarOrder · M | S4 | Transport the centre-first star and extend of StarRestriction.prepare to centre-last order together. Give an actual restriction after the permutation. Reuse a general permutation action if available. |

**Checkpoint.** S6 closes the tensor comparison under the explicit hypotheses of SquarePreflatBound. A3 supplies an independent finite witness. Neither requires evaluating logarithms. T2 is an independent way to reduce the target price to the q-letter case.

## Placed prices and the square

Batch 2. Write W(q) for the charge of four unit-length q-letter wires. The comparison required by [SquareAlphabetPrice.Cost.Squares.lift](../src/Arithmetic/SquareAlphabetPrice.agda) is

    W(q) + W(q) ≤ P₄(square C) + W(4q − 3).

Here + denotes the price monoid operation. P₄ and P₅ evaluate different lists of sites. An unrestricted shape-only price cannot distinguish a radial wire of length 1 from a diagonal of length 2.

**H1 · research owner, SquarePriceTransport.** Inspect TensorPrefixPush, WireMove, WireRewrite and the actual price arguments of SquareValue and SquarePreflatBound. Specify the smallest transport needed for adjoining a singleton, simultaneous site and leg permutations, and multiplying tensors at the same sites. Derive a concrete singleton-at-end instance first. Make the placement explicit in each application. An equality of prices under arbitrary permutations of tensor legs while fixing positions is generally false. Check that the polymorphic price parameters can be instantiated without imposing laws on unrelated arities. If necessary extract a fixed-arity version and recover the existing theorem as a client. Publish the exact types before dispatching P1–P4.

| ID | File · effort | Needs | Acceptance test |
|---|---|---|---|
| P1 | SquareSingletonPrice · E | H1 | Transport the extended weighted square back to four sites using SquareValue.alive. Cover both centre orders used by the clients. |
| P2 | SquareRadialPrice · M | H1,S4 | Price the radial star by four unit wires. Derive the bound from individual wire prices and products. Use it for both q and L. |
| P3 | SquareDiagonalPrice · M | H1,T3 | Price the two q-letter opposite pairs by W(q) using two distances of 2. Require the local wire law only at the two actual pairs. |
| P4 | SquarePowerPrice · M | H1,T2,P3 | Derive W(q)+W(q) ≤ P₅(U) from the power lower law and nonvanishing, or apply P3 at q² and wire growth. Keep the route with fewer hypotheses. |
| P5 | SquareSourcePrice · M | S3,S5,P1,P2 | Prove P₅(source C) ≤ P₄(square C)+W(L) by product and transport. Avoid assuming a bound on the assembled source. |
| P6 | SquareSingleAlphabet · E | S6,P4,P5 | Chain the three inequalities. Rewrite L = 4q−3 by natural arithmetic with q positive. Cover q=1 without cancellation by log q. |
| P7 | SquareUpperPlaced · M | T4,P1,P2 | Supply the star budget and erasure for the upper bound of SquareValue. Check the nonzero requirement on each invocation. |
| P8 | SquareAlphabetLift · M | P6 | Feed the comparison uniformly at q raised to each positive power into lift. Check that SquareAlphabet.units supplies the entrywise inverses. Keep the fixed loss explicit. |
| P9 | SquareValuePlaced · M | P7,P8 | Instantiate Value.Bounds.exact or combine the two bounds directly. State the result as equality with W(q). List remaining assumptions on placement, order, grouping and growth. |

**H2 · research owner, preflat specialization.** Recover P9's remaining laws from one consistent preflat model. Separate a derivation of the general wire law from its evaluation at real logarithms. If the model only gives monotonicity on nonzero tensors, do not extend it to zero by fiat. A proof of W(q) = 4 log q and the discharge of the model assumptions are required for the full Theorem 7.8. The general mean-width theorem is not a prerequisite for the finite calculation.

## Batch 3 · fewer shared copies

Independent of geometry. Work over the commutative semirings and coefficient laws of [MapDegeneration](../src/Arithmetic/MapDegeneration.agda). The list-polynomial client currently uses a ring. For m+1 legs, degree h and power k, [SlotCount](../src/Arithmetic/SlotCount.agda) gives binom(kh+m,m). This is a count of the construction. Cancellations can reduce it.

| ID | File · effort | Needs | Acceptance test |
|---|---|---|---|
| B1 | MapDegeneration · M | — | Factor Powers.restrict through restrict-with taking slots m (k·h) ≤ budget. Use MapCoefficient.extract-with and length-map. Recover the old signature by overhead and check direct clients. |
| B2 | BinomialPower · E | B1 | Instantiate restrict-with via slots≡choose. Check k=0 and m=0. Preserve multiplication and unit hypotheses for the constant embedding. |
| B3 | ListMapDegeneration · E | B2 | Export the ring specialization using its private constant laws. Replace the repeated constant multiplication proof in SquarePreflatBound only if the resulting instance agrees definitionally. |
| B4 | SquareBinomialPower · E | B3 | Apply B3 to SquareActionLead.At.leading. For n=k=1 compare 210 slots with 2401 in the padded witness. Check the actual restriction type. |
| B5 | SquareSourceBinomial · M | B4,A3 | Compose the sharper certificate with the lifted source restriction. Factor out the part of A3 independent of the copy count. |

| ID | File · effort | Needs | Acceptance test |
|---|---|---|---|
| D1 | SingleSlotRestriction · E | — | Given t in the family returned by MapCoefficient.expand, and zero actions elsewhere on T, construct a Restricts witness with the selected maps. Use SelectionScatter.sum-single and the expansion equation. |
| D2 | VanishingLeg · M | — | A zero matrix anywhere in a spine of maps forces zero action on every tensor. Reuse act-cong and finite sum laws. Check a middle leg and a dimension zero. |
| D3 | ActiveSlotSum · M | — | For an injection Fin r → Fin N and f zero off its image, equate the full and selected sums. Use selection/scatter or finite reindexing. Include r=0. |
| D4 | ActiveSlotRestriction · E | D3 | Reindex expand with the supplied injection. Use indexed-copy-restricts to produce exactly r copies. Check whether r=0 is supported by that witness and state the boundary explicitly. |
| D5 | DegreeProfilePruning · M | H3,D2,D4 | From supplied per-leg degree supports, eliminate profiles with an excluded coefficient. Require proofs of zero outside the supports. No test for equality of ring elements. |
| D6 | UniqueDegreeAction · M | H3,D1,D2 | For lower degrees dᵢ with sum h and zero coefficients below each dᵢ, show all profiles except d vanish. Produce the restriction directly from the selected coefficient matrices. |
| D7 | ConstantLegExtraction · M | D5 | Delete a leg supported only in degree zero from profile enumeration while retaining its map in the action. Give the reduced binomial count and handle the last active leg separately. |

**H3 · research owner, DegreeProfileExpansion.** Refine the indexing in MapCoefficient.expand without replacing the recursive algorithm. Prove a bijection between its slots and degree vectors of total t. For one leg the profile is [t]. At positive degree split on zero versus positive first coordinate, matching the existing join order. Prove that the map at each slot acts like the corresponding coefficient matrices. First release decoding and the action identity, then completeness and uniqueness. Check that the coefficient laws suffice for iterated tails. Leading degree of the total action alone does not give a unique profile.

## Batch 4 · finite geometry for Theorem 3.4

[TrianglePrice](../src/Arithmetic/TrianglePrice.agda) already uses the constructive Paraboloid and TrianglePacking route. Its price premises and the geometry of the cuts are the relevant gaps. Use the sign convention of CutExcess, w = e + δ. Work over its actual scalar domain or supply a proved change of domain.

| ID | File · effort | Needs | Acceptance test |
|---|---|---|---|
| G1 | ProjectionCutSum · E | — | Sum ProjectionCut.Interval.width-add over a finite list with integer weights. Derive the total cut equality by distributivity. Include a touching interval and a zero weight. |
| G2 | SegmentExtrema · E | — | For an integer linear form, a point satisfying a denominator-cleared convex combination of two endpoints projects between their minimum and maximum. Require a positive denominator. |
| G3 | ProjectionHull · M | G2 | Extend projected bounds through finite hull certificates. Adding such sites preserves both extrema of a nonempty family. Use the existing convex-combination representation. |
| G4 | SegmentWidth · E | G2 | For a family containing both endpoints and lying on the segment, compute each projection span as the absolute projected endpoint difference. Combine with G1's sum convention. |
| G5 | CutIntersectionPrice · M | — | From membership of the two seam endpoints and segment certificates for the remaining seam sites, obtain its label price by PathHull.collinear. State the scalar compatibility needed for CutExcess. |
| G6 | HullCutPrice · M | — | Feed actual added cut points into PathHull.hull-invariant and derive the δ(Z∪C)=δZ premise. Reuse the mask conversions from CutIntersection. |
| G7 | CutStep · M | G1,G4–G6,H4 | Apply cut-excess with nonempty seam and Intersecting. Derive δK=wK from the segment law in the chosen geometry. Check that the excess has the correct sign. |
| G8 | TriangleWirePrice · M | H1 | Factor TriangleSelection.triangle into three placed wires, derive the wires premise of TrianglePrice and specialize perimeter. Check whether monotonicity requires nonzero outputs on the packing restrictions. |
| G9 | FiniteHullBound · M | G7,G8 | Feed concrete leaf bounds and cut steps to CutInduction and SupportingCuts. Handle degenerate leaves explicitly. State the required decomposition witness. |
| G10 | FarPointConclusion · E | G9,H5 | Obtain the eventual k·e ≤ K bound for the original hull by supporting cuts, then apply FarPointSqueeze.squeeze-past. Check K is independent of k. |

**H4 · research owner, cut geometry.** For a convex polygon and a line meeting it, prove that the two projected pieces cover the projected hull and that their overlap is the projected seam. For the latter, join points in opposite halves with equal projection. Construct the crossing with that same projection. Treat a segment contained in the line separately. Start with rational data. Supply endpoint witnesses and bridge to G1. Finite sampled widths satisfy additive cut identities, but a general sample need not agree with the Euclidean segment price. Keep that calibration explicit.

**H5 · research owner, Euclidean completion.** Construct a terminating polygon cut tree and the supporting chains for the two added distant points. Derive a uniform excess estimate by rationalizing the length difference, then extract an explicit threshold for G10. Prove Euclidean width calibration separately. Check the triangle and segment normalizations against [Eto, Appendix A.1](https://hexagonmath.org/pdf/2612.04265v1#page=44) before changing scalar domains.

*H5 status (open).* Proved: far-point excess ([EuclidNewton](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/EuclidNewton.agda)), projection-chain identity over ℚ ([ProjectionChain](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ProjectionChain.agda)), witness-style lengths ([EuclidLength](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/EuclidLength.agda)), clip identity ([ConvexClipTransport](https://github.com/verify-right/agda-convex-geometry/blob/develop/src/Arithmetic/ConvexClipTransport.agda)). Open: terminating cut tree (recursion on hull-reduced Y±, A.9), zonogon identity as sets, width calibration (no polygon-level width functional yet), ordered-group carrier for `CutStep`/`FiniteHullBound`/`CutSiteHull`, universal `pair-length`.

## Batch 5 · two-site arithmetic comparison

The target is [Eto, Proposition 5.5](https://hexagonmath.org/pdf/2612.04265v1). Keep the integer Smith calculation, the field rank calculation and the normalization by distance separate. Start with supplied normal forms.

| ID | File · effort | Needs | Acceptance test |
|---|---|---|---|
| R1 | TwoSiteSplitFactors · M | — | Given invertible row and column transformations to a rectangular identity block over a field, construct U,V,L,Rgt with X=UV, LU=I and V Rgt=I as required by TwoSiteNormalForm.Factors. Include rank zero. |
| R2 | TwoSiteNormalPrice · E | R1 | Apply TwoSitePrice.grouped via price congruence to the original X. Test a rectangular matrix with a zero row. Keep unscale's positive width separate. |
| R3 | SmithRationalBlock · M | — | Normalize a rectangular rational diagonal with r explicitly nonzero entries followed by zeros to the identity block using row scaling. Return both inverse maps. |
| R4 | SmithChangeOfScalars · M | — | Transport the existing integer Smith factorization and inverse equations to ℚ by a ring homomorphism. Reuse matrix sum and multiplication transport. Identify the first missing bridge if representations differ. |
| R5 | SmithRankPrice · M | R2–R4 | For an integer matrix with a supplied Smith result, evaluate its rational two-site normalized price by the number of nonzero invariant factors. Match the rank convention used by RankLossThreshold. |
| R6 | RankThresholdFamily · E | — | Package the family of thresholds for positive a<b and 0<h<D at every k≥Da. Transport a pointwise geometric rank bound to All over the given prime list. Discharge positivity and power-index shifts. |
| R7 | RankBudgetContradiction · E | R6 | A strict reverse inequality to the conclusion of rank-loss-threshold excludes simultaneous approximants. For a witnessed bad prime require decidable local tests or explicit finite search. |
| R8 | TwoSiteTransfer · M | R5,R6,H6 | Substitute the rational rank price into the geometric rank-gap hypotheses. Retain all prime uniqueness, power and approximation witnesses. Produce the finite cross-multiplied statement. |

**H6 · research owner.** Recover the precise normalization in Proposition 5.5. Pass from a strict price gap to a uniform rational rank ratio a/b below one with the correct power offset. Treat rank zero and coincident sites before dividing. Separate the choice of approximants, the prime budget estimate and removal of the finite slack. A single bound on one power cannot justify the limiting comparison.

## Longer objectives

| Priority | Research goal | First useful handoff |
|---|---|---|
| H7 | Eto 3.5, normalized spectral point | Derive the NormalizedPrice and NormalizedSum inputs from a positive-width preflat. Isolate exponentiation, order reflection, the zero convention and direct-sum step. Apply DirectSumAdditivity. |
| H8 | Eto A.11(a), joint convexity | Turn strict rational slack into a uniform error budget for the existing degree and fermionic splitting lemmas. Release the single moving-leg case first, then several segments, then the midpoint iteration. Use PlacementMotion and PlanarTranslation for the later implications. |
| H9 | General tensor transformations | Try finite coefficient jets with a cutoff-indexed product law on a second coefficient model. Demand precision through kh. Test fibre sums on a second non-injective label map before introducing categorical machinery. |
| H10 | HN stability, independent branch | Test whether ApproximateOrder's pairwise bound yields a finite chain selection theorem with explicit gaps. Keep this independent of the spectral arguments. |
| H11 | Modular comparison, open research | Pursue explicit two-site certificates after R8. Search for obstructions to multipartite extensions before proposing determinant analogues. No finite list of spectral tests is presumed complete. |

The [general spectral route](../README.md#general-spectral-geometry) remains available for curvature and higher-dimensional structure. It is not a dependency of the five-site action. For [Perrone's fibrewise squares](https://arxiv.org/abs/2612.30931v1), distinguish a bound on a whole fibre from an entrywise bound. Folding a row (1,1) costs 2, whereas folding either identity row costs 1. This scalar estimate alone provides no restriction witness.

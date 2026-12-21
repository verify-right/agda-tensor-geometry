# Theorem index

Every entry is machine-checked in Agda with `--safe --without-K`, with no postulates and no holes. All results are constructive. "Example" means an executable check by `refl`. The tutorial derivations are in `ATG-TEXTBOOK.md`

## Lattices and Harder–Narasimhan series

| Module | Result |
|---|---|
| [`Lattice.Valued`](../src/Lattice/Valued.agda), [`Lattice.ModularLaw`](../src/Lattice/ModularLaw.agda) | For a modular ℕ-valuation, directed rank distance satisfies `rel-meet` (rel x y = val x ∸ val (x ∧ y)) and `rel-triangle`. Join and meet with a fixed element are contractions (`rel-sup-le`, `rel-inf-le`). The symmetrized distance satisfies `dist-triangle`. In a strictly valued lattice `m ≤ c ⇒ (x∨m)∧c ≈ m∨(x∧c)`. |
| [`Lattice.Interval`](../src/Lattice/Interval.agda) | Second isomorphism theorem `[x∧y, y] ≅ [x, x∨y]` for strict modular valuations. |
| [`Lattice.Submodular`](../src/Lattice/Submodular.agda), [`Optimize.Extremal`](../src/Optimize/Extremal.agda) | Gap submodularity defect; minimizers of a submodular function are closed under ∧, ∨ (greatest and least exist). |
| [`Lattice.Maps`](../src/Lattice/Maps.agda), [`Lattice.ApproxLift`](../src/Lattice/ApproxLift.agda), [`Lattice.ExponentVectors`](../src/Lattice/ExponentVectors.agda) | Contraction of relative size under monotone maps; approximate lifts; the divisor lattice of exponent vectors. |
| [`Lattice.JointGrade`](../src/Lattice/JointGrade.agda), [`Lattice.Polarization`](../src/Lattice/Polarization.agda) | Joint-grade matrix of two chains; `D2 = ‖·‖²ʳ + ‖·‖²ᶜ − 2·pair`; `D2-transpose`: D2 is symmetric under swapping the two flags.; `D2-transpose` (symmetric in the two flags), `D2-nonneg`. |
| [`HN.Slope`](../src/HN/Slope.agda), [`HN.Covers`](../src/HN/Covers.agda), [`HN.Series`](../src/HN/Series.agda), [`HN.FiniteProducer`](../src/HN/FiniteProducer.agda) | Slopes, semistability, HN certificates, a finite producer. |
| [`HN.Threshold`](../src/HN/Threshold.agda), [`HN.ThresholdArith`](../src/HN/ThresholdArith.agda) | Greatest and least maximizers of `D − tρ` along an HN series. |
| [`HN.Uniqueness`](../src/HN/Uniqueness.agda), [`HN.Chainwise`](../src/HN/Chainwise.agda), [`HN.Flag`](../src/HN/Flag.agda), [`HN.Objective`](../src/HN/Objective.agda) | Dominance and uniqueness; chainwise bound; HN flag with integer grades; objective gap `J(F) − J(H) = D2 + 2(pair − ID(F)) ≥ D2 ≥ 0`. |
| [`HN.Stability`](../src/HN/Stability.agda) | `stability`: from the two objective gaps `d ≤ J₁(F₂) − J₁(F₁)` and `d ≤ J₂(F₁) − J₂(F₂)`, `d ≤ (D₁−D₂)(F₁) − (D₁−D₂)(F₂)` (integer arithmetic). `lipschitz`: `d ≤ X`, `X² ≤ L2·d`, `0 ≤ L2` ⇒ `d ≤ L2` (squared form of `d(F₁,F₂) ≤ L`). |
| [`Lattice.PolarizationZero`](../src/Lattice/PolarizationZero.agda) | `D2-zero`: `D2 = 0` ⇒ for every cell, `mᵢⱼ = 0` or `hᵢ = gⱼ` (sum of nonnegative terms); `sumZ-nonneg`, `sumZ-zero`, `nonneg-zero`. |
| [`Lattice.TensorPairing`](../src/Lattice/TensorPairing.agda), [`Lattice.TensorPairingExample`](../src/Lattice/TensorPairingExample.agda) | Cornut (5.2) as a numerical identity on arbitrary finite tables m (p×q), n (p′×q′): `tensor-pair`: pair(m⊗n, h⊞h′, g⊞g′) = total n·pair m + total m·pair n + deg_m h·deg_n g′ + deg_m g·deg_n h′ (rows (i,k), columns (j,l), entry mᵢⱼnₖₗ, grades added). Also `tensor-total`, `tensor-deg`, `tensor-norm²` (adds 2·deg·deg), `tensor-D2`: D2(m⊗n) = total n·D2(m) + total m·D2(n) + 2·Δ₁Δ₂ with Δ = Σ mᵢⱼ(hᵢ−gⱼ) = deg h − deg g (`Δ-split`), so the cross term vanishes when one factor has unchanged degree; `tensor-pair-sym`; `pair-shift`, `pair-scale`. Not proved: that the joint grades of tensor-product filtrations of lattices are the tensor table; associativity; the tensor type as a sorted multiset. |
| [`Lattice.TensorApartment`](../src/Lattice/TensorApartment.agda), [`Lattice.TensorApartmentExample`](../src/Lattice/TensorApartmentExample.agda) | Cornut (5.2) for the joint grades of *actual* filtrations, when both pairs are split on a common apartment ([`HN.Apartment`](../src/HN/Apartment.agda) atom counts): the atoms of the tensor are pairs of atoms, so `tensor-cells-to-atoms` turns a weighted sum over tensor cells into a double atom sum, `tensor-pair-atoms` identifies the tensor pairing with it, and `tensor-pair-split` gives the identity. Grade additivity on atoms is a hypothesis about the chosen tensor filtration; general filtration pairs are not covered. |
| [`Lattice.Rearrangement`](../src/Lattice/Rearrangement.agda), [`Lattice.RearrangementExample`](../src/Lattice/RearrangementExample.agda) | Rearrangement inequality for cumulative joint-grade tables r (r i j = dim(Fᵢ∩Gⱼ)). `Frechet` records the Fréchet constraints (0 ≤ r ≤ margins, r ≥ Rᵢ+Cⱼ−N, vanishing far boundary); `lower i j = max(0, Rᵢ+Cⱼ−N)` and `upper i j = min(Rᵢ,Cⱼ)` have the same margins (`lower-0j`, …, `upper-iq`) and bracket r (`lower≤`, `≤upper`). `pair-lower`, `pair-upper`: for nondecreasing weights γ, δ, pair(lower) ≤ pair(r) ≤ pair(upper) (from `Lattice.PairingMonotone.pair-monotone`). Not proved: Cornut Thm 10; Bruhat relation. |
| [`Lattice.RearrangementTable`](../src/Lattice/RearrangementTable.agda) | `Full.frechet`: a table r vanishing for i ≥ p and j ≥ q whose joint grades `w r i j` are nonnegative satisfies `Lattice.Rearrangement.Frechet p q r` (nonnegativity, r ≤ margins, r ≥ Rᵢ+Cⱼ−N). Proof by downward induction on the column differences dᵢⱼ = wᵢⱼ + dᵢ₊₁ⱼ and on the rectangle mass. |
| [`Lattice.RearrangementEquality`](../src/Lattice/RearrangementEquality.agda) | `pair-eq⇒`: if a ≥ b have equal boundary and γ, δ are strictly increasing (Δγᵢ > 0 for 0 < i < p, Δδⱼ > 0 for 0 < j < q), then pair a = pair b implies aᵢⱼ = bᵢⱼ for 0 < i < p, 0 < j < q. With `Lattice.Rearrangement`, a Fréchet-bounded table attaining the pairing of `upper` or `lower` equals it. `Σ<-zero⇒`: a sum of nonnegative terms vanishes termwise. |
| [`Lattice.RearrangementDistance`](../src/Lattice/RearrangementDistance.agda) | `distance-max`, `distance-min`: among couplings with prescribed margins, any quantity C(margins) − 2·pair — by [`Lattice.Polarization`](../src/Lattice/Polarization.agda) `polarization`, the squared distance — is largest at the antitone coupling and smallest at the comonotone one. Numerical tables only; realizability of a prescribed table is [`Lattice.FlagTableRealization`](../src/Lattice/FlagTableRealization.agda). |
| [`Lattice.BruhatPairing`](../src/Lattice/BruhatPairing.agda) | `bruhat-pair`, `bruhat-distance`: complete flag tables have equal margins, so the tableau comparison of [`Lattice.TableBruhat`](../src/Lattice/TableBruhat.agda) (u ≤B v iff v's table is entrywise smaller) gives pair(v) ≤ pair(u) and d²(u) ≤ d²(v) for nondecreasing grades: rising in the Bruhat order moves the flags apart, with equal flags closest. Tables only; no statement about realizing configurations. |
| [`Arithmetic.TensorType`](../src/Arithmetic/TensorType.agda), [`Arithmetic.TensorTypeExample`](../src/Arithmetic/TensorTypeExample.agda) | Type of a tensor product as the decreasing sort of the pairwise grade sums: `pairSums`, `tensorType`, `tensorType-decreasing`, `tensorType-length` (m·n entries), `tensorType-total` (T(a⊗b) = n·T a + m·T b). `pairSums-comm`, `tensorType-comm`: symmetry up to permutation. `pairSums-assoc`: pairSums (pairSums a b) c ≡ pairSums a (pairSums b c). `pairSums-↭ˡ`, `pairSums-↭ʳ` (compatibility with permutations), `tensorType-assoc` (up to permutation). Not proved: identification with the type of an actual tensor-product filtration. |
| [`Arithmetic.TransversePairing`](../src/Arithmetic/TransversePairing.agda), [`Arithmetic.TransversePairingExample`](../src/Arithmetic/TransversePairingExample.agda) | Cornut, Mazur's inequality and Laffaille's theorem, Thm 10 (numerical step). `tr μ z = W (reverse z) μ` is the anti-sorted pairing; `opp-decreasing` (opp z is decreasing for decreasing z), `W-opp` (W (opp z) μ = −tr μ z), `tr-anti`: ν ≼ μ and z decreasing give tr μ z ≤ tr ν z, by `Arithmetic.AbelMajorization.weights-mono`. Not proved: that tr is the transverse pairing of cocharacters. |
| [`HN.Variational`](../src/HN/Variational.agda) | For the HN flag H and any integer-graded flag F (`Against`): `minimal` J(H) ≤ J(F); `gap` D2 ≤ J(F) − J(H); `optimal` J(F) ≤ J(H) ⇒ D2 = 0 and pair = ID; `grades-match` a minimiser has H's grades on every cell of positive multiplicity. Cornut, Proposition 2.12, (1)⇒(2) for flags. The converse, (2)⇒(3), says a minimiser has semistable graded pieces of the matching slopes and is open. Source: C. Cornut, *On Harder–Narasimhan filtrations and their compatibility with tensor products*, Confluentes Math. 10 (2018), no. 2, 3–49, [doi:10.5802/cml.49](https://doi.org/10.5802/cml.49). André, *Slope filtrations*, Confluentes Math. 1 (2009), 1–85, [arXiv:0812.3921](https://arxiv.org/abs/0812.3921), states the semistability axiom used there; it is not this direction.  `polygon-at-drop`: a minimiser has E = 0 (lies on the HN polygon) at each strict drop of its grades. |
| [`Presentation.F2VariationalExample`](../src/Presentation/F2VariationalExample.agda) | H against its own chain: `self-d2 : D2 ≡ 0`, `self-minimal`. |
| [`Finite.CauchySchwarz`](../src/Finite/CauchySchwarz.agda) | ℕ-indexed integer Cauchy–Schwarz `(Σaᵢbᵢ)² ≤ (Σaᵢ²)(Σbᵢ²)` (induction with a partial Lagrange identity); `ratio-bound`: `Σu² ≤ N·Σuδ` ⇒ `Σu² ≤ N²·Σδ²`. Counterpart of [`Algebra.OrderedSums.cauchy-schwarz`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Algebra/OrderedSums.agda) (agda-linear-algebra, `Fin n`, abstract ordered ring). |
| [`Finite.WeightedCS`](../src/Finite/WeightedCS.agda) | `weighted-cs`: `(Σᵢⱼ mᵢⱼaᵢⱼ)² ≤ (Σᵢⱼ mᵢⱼ)(Σᵢⱼ mᵢⱼaᵢⱼ²)` for ℕ-weights over a double index; proved from `0 ≤ Σ m(Wa−S)² = W(WQ−S²)`, no square roots. |
| [`HN.LayerCake`](../src/HN/LayerCake.agda) | Threshold (layer-cake) decomposition for ℕ-grades: `cnt` is an initial segment for decreasing grades (`cnt-prefix`); `cell-dist`: `Σ_s([s≤x]+[s≤y]−2[s≤x][s≤y]) = \| x−y \| `; `distance-sum`: `Σ_s Σᵢⱼ mᵢⱼ(…) = Σᵢⱼ mᵢⱼ \| nᵢ−n′ⱼ \| `; `psum`, `tel`. `rect-threshold`: for decreasing ℕ-grades n, n′ ≤ W and any table m, `Σ_{s<W} [R(c_s,q)+R(p,c′_s)−2R(c_s,c′_s)] = Σᵢⱼ mᵢⱼ· \ |
| [`HN.ThresholdBound`](../src/HN/ThresholdBound.agda) | `stair`: Abel summation `Σⱼ nⱼ(Φ(j+1)−Φj) = Σ_{s<W}(Φ(cnt s)−Φ 0)`; `cap`/`DecOn`: monotonicity only on `[0,p)`. |
| [`HN.PerturbationBound`](../src/HN/PerturbationBound.agda) | `Pairs.Lip`: ` \| Δy−Δx \| ≤ B·(val y−val x)` for `x ≤ y`; `pair-bound`: ` \| ΔF−ΔG \| ≤ B·(val F+val G−2val(F∧G))` for arbitrary `F, G`. `Flags.Grades.main`: for ℕ-grades, `(Σ nⱼΔΦ₁ − Σ n′ⱼΔΦ₂)² ≤ B²·(Σm)·Σ m(nᵢ−n′ⱼ)²`. `Flags.rank-total`: `Σm = val C₁p − val C₁0`. `Signed.signed-main`: same for ℤ-grades decreasing on `[0,p)` (shift by `Σ \| g \| `). `Cover.cover-lip`: `Lip` from cover bounds in graded lattices (`Refine`, `Strict`). |
| [`HN.PerturbationBudget`](../src/HN/PerturbationBudget.agda) | Budgets compose: `lip-meet` (`val(x∧A)`: 1), `lip-add`, `lip-neg`, `lip-sub`, `lip-scale`; `lip-Dμ`: `Dμ` has budget `Σw`; `lip-Δ`: `Dμ μ − Dμ μ′` has budget `Σw+Σw′`. |
| [`HN.PerturbationTransport`](../src/HN/PerturbationTransport.agda) | `Transport.pullback`: budget `B` of Δ on L₂ gives budget `B·α` for Δ∘F along a monotone α-rank-Lipschitz F; `Counit.counit-slack`: ` \| Δy − Δ(F(G y)) \| ≤ B·ε` for a Galois connection with rank defect ≤ ε. |
| [`HN.LengthBudget`](../src/HN/LengthBudget.agda) | `Defect.lip-defect`: `w·val(x∧Q)` has rank budget `w`; `defect-range`: `0 ≤ w·val(x∧Q) ≤ w·val Q`; `lip-extend`: `Dμ((w,Q)∷μ) − Dμ μ` has budget `w`, independent of `μ` (shape of the BKF length estimate `0 ≤ t(M₂)−t(M₁) ≤ (q−1)·length Q`). |
| [`HN.Game`](../src/HN/Game.agda) | Constructive finite layer of Chen–Jeannin *Harder–Narasimhan Games* (Lean `PayoffFunction/{Defs,GameValue,NashEquilibrium}`): witnessed guarantees `AU/AL/BL/BU`; `AU-AL`, `BL-BU`; `Certificate` (response functions α, β ⇒ `BU v`, `AL v`, `certificate-bounds`: B ≤ v ≤ A); `FirstMover.guarantee`/`first-mover` (well-founded `>`, witnessed maxima, weak slope-like at ⊤ ⇒ `AU m`, `BL m`, m = min μ(·,⊤); replaces the WeakACC sequence argument); `Perturbation`: ε-closeness shifts each guarantee by ε, `A-gap`, `B-gap`, `equilibrium-gap` (2ε). Not ported: convexity transport, restriction, duality, seesaw equivalence, Nash-equilibrium iff-statements, numerical slope instance. |
| [`Presentation.GameExample`](../src/Presentation/GameExample.agda) | Three-point game, payoffs (1,3,2): certificate for v = 2 and `AU 2`, `BL 2`. `fm : FirstMover` instance; `value-is-2`, `first-move-is-0` evaluate the first-mover recursion (the executable optimisation algorithm). |
| [`HN.Seesaw`](../src/HN/Seesaw.agda) | Slope-like (four alternatives) ⇔ seesaw trichotomy for l = μ(x,y), t = μ(x,z), r = μ(y,z) in a decidable total order (`slope4⇒seesaw`, `seesaw⇒slope4`); `total<right⇔left<total`; `weak-slope` gives the hypothesis [`HN.Game.FirstMover.slope`](../src/HN/Game.agda). Port of `isSlopeLike_iff_seesaw`. |
| [`HN.GameDuality`](../src/HN/GameDuality.agda) | Order duality: reversing X, the payoff order and transposing μ exchanges the players: `AU-dual⇒BL`, `BL⇒AU-dual`, `AL-dual⇒BU`, `BU⇒AL-dual`. |
| [`HN.GameRestrict`](../src/HN/GameRestrict.agda) | Restriction of a game to [lo,hi] (`Restrict`); semistability at v (A has an `AU v` move on every [⊥,y]); `semistable⇒BU` and `semistable⇒AU` (given transitivity and ⊤ top). `Nash v` (AU v and every BL s ≤ v) ⇔ semistable at v: `semistable⇒Nash`, `Nash⇒semistable` (given first-mover values on the restrictions [⊥,y]). Witnessed form of `IsSemistable.hasNashEquilibrium`/`isSemistable_of_hasNashEquilibrium`. |
| [`HN.Mediant`](../src/HN/Mediant.agda) | Rank–degree slopes are seesaw: with cross = δ₂ρ₁ − δ₁ρ₂, `total-minus-left` and `right-minus-total` show t − l and r − t both equal cross/(ρ₁ρ-products) in sign; cross-multiplied, no division. |
| [`HN.ConvexSlope`](../src/HN/ConvexSlope.agda) | Slopes of a supermodular degree are convex payoffs in the sense of Chen–Jeannin (`Convex.lean`, `IsConvex`): `rank-transport` (ρx − ρ(x∧y) = ρ(x∨y) − ρy) and `degree-transport` (D x − D(x∧y) ≤ D(x∨y) − D y), i.e. μ(x∧y,x) ≤ μ(y,x∨y) with common denominator. Not ported: greatest breakpoints. |
| [`HN.ConvexGame`](../src/HN/ConvexGame.agda) | Convex payoffs on a lattice (μ(x∧y,x) ≤ μ(y,x∨y)): `AU-meet-join`, if ¬x ≤ w, u ≤ x∧w and A has an `AU s` move on [w, x∨w] then A has one on [u, x] (witnessed `IsConvexOn.A_le_A_sup`). `AL lo hi s` (A's value ≥ s): `AL-glue` (witnessed `inf_le_A`: lower guarantees on [x,y] and [y,z] glue to [x,z]), `AL-anti-left`, `AL-eq-of-ge` (witnessed `A_eq_of_ge`: if every lower guarantee of [y,z] holds on [x,y], then [y,z] and [x,z] have the same lower guarantees; needs decidable ≤). `Breakpoint a b x` (witnessed Chen–Jeannin `IsBreakpoint`) and `A-eq-A-of-lt`: for a breakpoint x of [a,b] and x < y ≤ b, A's lower guarantees on [a,y] and [x,y] coincide (witnessed `IsBreakpoint.A_eq_A_of_lt`; needs decidable ≤ and decidability of `AL a x t`, the classical case split of the Lean proof). |
| [`HN.JordanHolder`](../src/HN/JordanHolder.agda) | Cover chains a ⋖ m₁ ⋖ … ⋖ mₙ ≈ b in a valued lattice: `length-val` (n = val b − val a) and `jordan-hölder` (two cover chains with the same endpoints have equal length). Special case of the Chen–Jeannin Jordan–Hölder length invariance; general payoff version not ported. |
| [`HN.JordanHolderUnrefinable`](../src/HN/JordanHolderUnrefinable.agda) | Jordan–Hölder for unrefinable chains in a strictly valued lattice with decidable order: `diamond` (two distinct unrefinable steps from a meet again at the join), `extend`, `jordan-hölder` (two chains between the same endpoints have equal length), `cover⇒unref`. Generalises [`HN.JordanHolder`](../src/HN/JordanHolder.agda) (cover chains), where steps may have valuation difference above one. |
| [`HN.JordanHolderPayoff`](../src/HN/JordanHolderPayoff.agda) (for a payoff in any partially ordered monoid; uses [`HN.StablePayoff`](../src/HN/StablePayoff.agda)) | Jordan–Hölder for slope payoffs (Chen–Jeannin `JordanHolderFiltration.length_eq`, integer rank–degree case): for a supermodular defect E ≤ 0 (semistability), the zero set Z of E is a sublattice (`Z-∨∧`, `ZL`) with the restricted strict valuation; Jordan–Hölder filtrations (steps of total slope, no intermediate point of equal slope) are unrefinable chains in Z, so `jordan-hölder` follows from [`HN.JordanHolderUnrefinable`](../src/HN/JordanHolderUnrefinable.agda). Proof by sublattice reduction, not the Lean argument. |
| [`Algebra.PoMonoid`](../src/Algebra/PoMonoid.agda), [`Algebra.PoMonoidInstances`](../src/Algebra/PoMonoidInstances.agda) | Partially ordered monoids (monotone addition, transitive antisymmetric order; no inverses, commutativity, totality or decidability), with `both-zero`; instances `ℤ-po` and the componentwise product `_×-po_`. [`Presentation.PoPayoffExample`](../src/Presentation/PoPayoffExample.agda): Jordan–Hölder for the common slope of two stability conditions (payoff in ℤ × ℤ, whose order is partial: `incomparable`). |
| [`HN.StablePayoff`](../src/HN/StablePayoff.agda) | Order-free core of the Jordan–Hölder setting for a payoff in any partially ordered monoid `G`: `Z-∨∧` (payoff-ε elements are closed under join and meet — the join/intersection statement for competing filtrations) and `step-equal` (successive stable factors carry the total slope). No valuation, no decidable order, no total order and no inverses in `G` are used. Restriction to intervals and the strict gap need subtraction and are in [`HN.StableInterval`](../src/HN/StableInterval.agda). |
| [`HN.StableInterval`](../src/HN/StableInterval.agda) | Integer-payoff restriction: for payoff-zero ends a ≤ b the relative payoff on [a,b] is E itself (`rel-is-E`), supermodular and semistable (`rel-super`, `rel-semistable`); `strict-gap`: an intermediate point of nonzero payoff has 0 < E b − E x. |
| [`HN.TypeNormalForm`](../src/HN/TypeNormalForm.agda) | Canonical form of graded rank profiles `[(rᵢ,gᵢ)]`: `normalize` drops rank-0 pieces and merges equal-grade neighbours; `normalize-reduced` (positive ranks, distinct neighbouring grades), `normalize-rank/degree/norm2` (Σr, Σrg, Σrg² preserved), `normalize-id` (fixes reduced profiles, so idempotent). Profile-level only; that HN flags have reduced profiles is not proved here. |
| [`Arithmetic.Majorization`](../src/Arithmetic/Majorization.agda) | Signed types as integer lists: prefix sums `P`, total `T`, majorization `_≼_`; `excess-tail` (for equal totals, prefix excess ⇔ tail excess), `opp` (reverse and negate), `opp-prefix` (P k (opp a) = P j a − T a for j+k = length a), `opp-≼` (opposition preserves majorization). Distinct from the tail-count order of [`Arithmetic.Domination`](../src/Arithmetic/Domination.agda)/[`Arithmetic.DiagonalCriterion`](../src/Arithmetic/DiagonalCriterion.agda). Cornut–Peche Irissarry §1.5 combinatorics; the sorted-concatenation, top-k length and exact-sequence results are not yet proved. |
| [`Arithmetic.SortedConcat`](../src/Arithmetic/SortedConcat.agda) | Sorted concatenation a ⊕ b of decreasing integer lists (standard-library insertion sort for the reversed order): `⊕-decreasing`, `⊕-total`, `⊕-length`, `⊕-↭`, `T-↭` (total invariant under permutation). |
| [`Arithmetic.SortDominance`](../src/Arithmetic/SortDominance.agda) | `insert-dom`, `sort-dom`: decreasing insertion sort maximises every prefix sum, P k xs ≤ P k (sort xs); `⊕-dominates`: P k (a ++ b) ≤ P k (a ⊕ b). Value-list form of the upper bound in the polygon sandwich (Cornut–Peche Irissarry §1.5; Hardy–Littlewood–Pólya §10.2); the exact-sequence statement is not proved. |
| [`Arithmetic.Legendre`](../src/Arithmetic/Legendre.agda) | `excess t γ = Σ max(γᵢ−t,0)`; `excess-upper` (P k γ − k t ≤ excess t γ, any list); `Cut`, `cut-excess`; for decreasing γ: `legendre-max` (excess = max_k (P k − k t), attained), `legendre-min` (P k = min_t (excess t + k t), attained at an entry of γ: finitely many breakpoints); `P-full`; `≼⇒excess` and `excess⇒≼`: majorization ⇔ excess domination (equal length and total). |
| [`Arithmetic.MajorizationClosure`](../src/Arithmetic/MajorizationClosure.agda) | `excess-++`, `excess-↭`, `excess-⊕` (excess is additive under concatenation, invariant under permutation); `⊕-mono` (sorted concatenation preserves majorization, via the Legendre criterion); `P-shift`, `shift-mono` (translation); `P-scale`, `scale-mono` (scaling by n ≥ 0). |
| [`Arithmetic.AbelMajorization`](../src/Arithmetic/AbelMajorization.agda) | Summation by parts for majorization: `W` (weighted sum), `Tails`, `abel-head` (hd s·(T b − T a) ≤ W s b − W s a for decreasing s under tail-sum domination), `weights-mono` (decreasing weights respect majorization); `sq`, `sum2-decreasing`, `abel-squares`, `squares-mono` (Σaᵢ² ≤ Σbᵢ², the Karamata inequality for x², Hardy–Littlewood–Pólya Thm. 108). |
| [`Arithmetic.MajorizationDecide`](../src/Arithmetic/MajorizationDecide.agda) | `Upto`, `check` (decides the prefix comparisons up to m), `bounded⇒all` (beyond the common length every prefix sum is the total), `≼?`: majorization of equal-length, equal-total types is decidable. |
| [`Arithmetic.KaramataEquality`](../src/Arithmetic/KaramataEquality.agda) | `W-sym`, `0≤i*i`, `split-zero`, `diff-expand` (Σ(bᵢ−aᵢ)² = sq a − 2·W a b + sq b), `sub-zero⇒eq`; `karamata-equality`: a majorized by b with sq a ≡ sq b forces a ≡ b. Strict-convexity rigidity; the proof sandwiches sq a ≤ W a b = W b a ≤ sq b by `weights-mono` and symmetry. |
| [`Arithmetic.ConvexFunctional`](../src/Arithmetic/ConvexFunctional.agda) | `trunc` (truncated sum Σ min(γᵢ,t)); `trunc-excess` (trunc + excess = deg); `trunc-criterion` (truncated-sum form of majorization at equal totals); `Hinges`, `hinge`, `hinge-mono` (nonnegative combinations of the hinges x ↦ max(x−t,0) are monotone under majorization), `functional`, `functional-mono` (with an affine degree term). |
| [`Arithmetic.TypeSandwich`](../src/Arithmetic/TypeSandwich.agda) | Numerical half of BKF §1.5.3 Lemma 6: `hinge-super` (the hinge is superadditive on nonnegative entries), `excess-sum`, `excess-neg`, `excess-zeros`, `dec-++-zeros`; `sandwich-ordered`: for nonnegative decreasing α, β of equal length, α ⊕ β is majorized by (α + β) ++ 0ⁿ, so the sandwich inv A ∗ inv C ≼ inv B ≼ inv A + inv C is never vacuous. Nonnegativity is needed (the hinge inequality fails at α = β = (0), t = −1). The module statement is not proved. |
| [`Arithmetic.ExactSequenceSandwich`](../src/Arithmetic/ExactSequenceSandwich.agda) | BKF §1.5.3 Lemma 6 from an invariant-factor `Certificate` (the two numerical consequences of exactness, supplied not constructed: `layer`, dim B/𝔪ᵏB ≤ dim A/𝔪ᵏA + dim C/𝔪ᵏC, which in types is a truncated-sum inequality; and `genk`, the k-generated bound of Lemma 5). `trunc-⊕`, `prefix-eq⇒eq`; `Bounds.lower` (inv A ∗ inv C ≼ inv B), `Bounds.upper` (inv B ≼ inv A + inv C, zero-padded), `Bounds.lower-equality` (equality at every k determines inv B as a type — a statement about invariant factors, not a splitting certificate). No Smith normal form over the ring is used. |
| [`Arithmetic.SortedMerge`](../src/Arithmetic/SortedMerge.agda) | For decreasing nonnegative types a, b: `merge-P` P k (a ⊕ b) ≤ P k a + P k b; `insert-P` (inserting x into m keeps P (k+1) below any bound B that both P (k+1) m and x + P k m respect); `P-tail`, `P-mono`; `sort-P`; `trunc-⊕` (truncated sums add over a merge); `split-certificate`: the `Certificate` of [`Arithmetic.ExactSequenceSandwich`](../src/Arithmetic/ExactSequenceSandwich.agda) for a direct sum of equal-length types, discharging the layer and k-generated hypotheses. |
| [`Arithmetic.RelativePositionTriangle`](../src/Arithmetic/RelativePositionTriangle.agda) | Type-valued triangle inequality d(L₁,L₃) ≼ d(L₁,L₂) + d(L₂,L₃) (BKF §1.5.4 Lemma 8) from a `Triangle` certificate: equal lengths, additive degrees (multiplicativity of the determinant) and the co-prefix inequality on the k smallest entries ([`Arithmetic.SmithProduct.prefix-mul`](../src/Arithmetic/SmithProduct.agda) in valuations). `coP`, `co⇒prefix` (co-prefix at k is the prefix inequality at n − k), `triangle` (all j, using `P-full` beyond the length). The matrix-to-list bridge and the DVR case are not formalized. |
| [`Arithmetic.HeightCalculus`](../src/Arithmetic/HeightCalculus.agda) | Compositional integer height certificates `Bound b x` (∣x∣ ≤ b): `bound-+` (heights add), `bound-*` (heights multiply), `bound-neg`, `bound-mono`, `bound-sum`, `bound-dot`. Syntax `Expr`, semantics `eval`, static bound `height`, soundness `sound`; since `sound` holds at every subexpression, one certificate bounds every intermediate value. Bit lengths are not formalized. |
| [`Presentation.HeightExample`](../src/Presentation/HeightExample.agda) | Computed certificates: (3·4 + (−5))·(7+2) evaluates to 63 with bound 153; a cancelling sum has value 0 and bound 20, showing the bound is a worst case, not tight. |
| [`Arithmetic.CRTBudget`](../src/Arithmetic/CRTBudget.agda) | CRT reconstruction as a resource certificate: `prod`, `recon`, `term-bound`, `recon-bound` (the computed sum is bounded by k·B²·M), `canonical-bound` (the answer is a residue modulo M), `budget-gap` (the explicit factor k·B² between the two). Sizes only; correctness of CRT is [`Algebra.LinearCRT`](../src/Algebra/LinearCRT.agda). |
| [`Presentation.CRTBudgetExample`](../src/Presentation/CRTBudgetExample.agda) | Moduli 3, 5, 7: M = 105, reconstruction 233 ≡ 23, intermediate certificate 15435 against an answer certificate of 105 (factor 147). |
| [`Algebra.AffineComposition`](../src/Algebra/AffineComposition.agda) | Composition of affine maps x ↦ (a ⊗ x) ⊕ b: pairs compose by (a, b) ∙ (a′, b′) = (a′ ⊗ a, (a′ ⊗ b) ⊕ b′), `apply-∙` shows this is composition of the maps, and `∙-assoc` needs only associativity of ⊗ and ⊕ and left distributivity — no units, commutativity or absorbing element. Two laws of `Algebra.ResourceComposition` are instances: error/Lipschitz with ⊗ = *, ⊕ = +, and retention/peak with ⊗ = +, ⊕ = flip ⊔, the max-plus reading of memory, where ⊕ has a unit that ⊗ does not absorb, so only the semigroup law is available. Their associativity proofs are now `cong proj₁`/`cong proj₂` of this one. |
| [`Algebra.ResourceComposition`](../src/Algebra/ResourceComposition.agda) | Resource profiles (work, peak, retain, err, lip) with one composition law per component: `work-∙` (additive), `peak-∙` (maximum offset by retention), `retain-∙`, `err-∙` (affine in the incoming error), `lip-∙` (multiplicative); `peak-≤-sum` (the additive memory estimate is only an upper bound). `∙-assoc` (associativity forces accumulating retention), `∙-identityˡ`, `∙-identityʳ` (needs the invariant retain ≤ peak), so profiles with that invariant form a monoid. |
| [`Algebra.RecursiveCost`](../src/Algebra/RecursiveCost.agda) | Rational exponents for recursive bilinear algorithms without reals: `rational-exponent` turns a certificate m^q ≤ n^p into cost (q·k) ≤ size (p·k) for every depth k, so log m / log n ≤ p/q is recorded as a comparison of powers of naturals; `exponent-trans` composes certificates. Executable: `strassen-cert` (7¹⁰ ≤ 2²⁹, checked by computation) and `strassen-bound`. Cost half only — correctness of the base algorithm is not proved and is not implied. The ω ≤ log₂ 7 bound is Strassen (1969); the certificate here is a weaker rational consequence. |
| [`Algebra.StrassenCorrect`](../src/Algebra/StrassenCorrect.agda) | Correctness half of the Strassen certificate: `strassen-correct`, over any ring R, commutative or not, the 7-multiplication scheme equals the standard 2×2 product entrywise (by [`Algebra.NoncommutativeSolver`](../src/Algebra/NoncommutativeSolver.agda)). Taking R = `Matrix.SquareRing.Mat n` gives the block step of the recursion costed in [`Algebra.RecursiveCost`](../src/Algebra/RecursiveCost.agda). [`Presentation.StrassenExample`](../src/Presentation/StrassenExample.agda): ℤ scalars, and 2×2 blocks of 2×2 integer matrices, with a check that the blocks do not commute. Pairs with [`Algebra.RecursiveCost.strassen-cert`](../src/Algebra/RecursiveCost.agda) (cost). Source: Strassen, Numer. Math. 13 (1969). |
| [`Algebra.StrassenCost`](../src/Algebra/StrassenCost.agda) | Recursive Strassen on 2^k × 2^k integer matrices, with operation counts, depth and coefficient growth tracked separately. `mults-closed` (7^k), `adds-closed` (adds k + 6·4^k = 6·7^k), `fewer-mults` (≤ 8^k); growth bound E k B (E 0 B = B², E (k+1) B = 4·E k (2B)) with `growth-closed` (16^k B²) and `growth-gap` against the final bound 2^k B² (ratio 8^k); `combine-bounds` is the step: seven products bounded by M give output blocks bounded by 4M, 2M, 2M, 4M. Cost model only: the recursion over blocks is not constructed, and the growth bounds are triangle-inequality upper bounds. [`Presentation.StrassenCostExample`](../src/Presentation/StrassenCostExample.agda): counts at depth ≤ 5 by evaluation and `one-level`, the first growth step checked against [`Algebra.StrassenCorrect.strassen`](../src/Algebra/StrassenCorrect.agda) over ℤ. |
| [`Arithmetic.ModularRepresentation`](../src/Arithmetic/ModularRepresentation.agda) | Exact integers versus modular representations. `unique-reconstruction`: integers bounded by F that agree modulo M > 2F are equal; `final-entry-bound`: entries of a 2^k × 2^k integer product with entries ≤ B are ≤ 2^k B² (`bound-dot`); `strassen-modulus`: any modulus above 2 · 2^k B² determines every entry; `modulus-vs-exact`: that requirement is at most twice the exact intermediate growth 16^k B² of [`Algebra.StrassenCost`](../src/Algebra/StrassenCost.agda), by the factor 8^k. A statement about sizes only; that residues of the scheme agree with the reduction of the exact result is not restated. |
| [`Algebra.CertifiedChain`](../src/Algebra/CertifiedChain.agda) | Global resource bounds from local certificates: `run` folds a list of stage profiles, `run-++` makes the fold a monoid homomorphism (regrouping a pipeline cannot change its bound), `chain-work`, `chain-retain` (sums), `chain-lip` (product of the error-amplification factors, the same law as [`HN.AdjunctionDefect.transport`](../src/HN/AdjunctionDefect.agda)) and `chain-peak` (peak ≤ sum of peaks, an inequality because a stage's peak is charged above earlier retention). Bounds on profiles; that a program matches its profile is a separate obligation. |
| [`HN.WeakAdmissibilityCertificate`](../src/HN/WeakAdmissibilityCertificate.agda) | Finite certificate of weak admissibility: a list xs that covers [a,b] up to ≈ (`Covers`) with D y ≤ D a for every entry (`Checks`) and tH b − tH a = tN b − tN a yields `WeaklyAdmissible a b` (`certify`), hence semistability of tH − tN at slope 0 by `HN.WeakAdmissibility.weakly-admissible⇒`. The covering list must come from the lattice; no enumeration is constructed here. |
| [`Arithmetic.AffineCycle`](../src/Arithmetic/AffineCycle.agda), [`Arithmetic.AffineCycleExample`](../src/Arithmetic/AffineCycleExample.agda) | Cornut's finite apartment model along one permutation cycle: the equation x p = x (next p) + u p on positions 0..m (next m = 0). `solve`: if Σ_{p≤m} u p = 0 then x p = −Σ_{j<p} u j is a fixed point; `obstruction`: any fixed point forces the cycle sum to vanish; `translate`: two fixed points differ by a constant. A permutation is a disjoint union of cycles, so existence is equivalent to vanishing cycle sums. Not proved: the decomposition of an arbitrary permutation into cycles (orbit boundedness is in `Arithmetic.AffineOrbit`). Permutation-coordinate computation only; no Frobenius descent. |
| [`Arithmetic.AffineOrbit`](../src/Arithmetic/AffineOrbit.agda), [`Arithmetic.AffineOrbitExample`](../src/Arithmetic/AffineOrbitExample.agda) | Iterating the affine map (T x) p = x (next p) + u p of one cycle. `iter-formula`: T^k x p = x (nextⁱ k p) + Σ_{j<k} u (nextⁱ j p). `nextⁱ-return`: one lap of m+1 steps returns every index; `rotate`: the cycle sum does not depend on the starting index (rotation invariance — the cycle average is well defined). `return`: T^{m+1} x = x + S on the cycle, hence `periodic` (S = 0: every orbit has period dividing m+1), `drift`: T^{k(m+1)} x = x + k·S, and `orbit-injective` (S ≠ 0: the laps are pairwise distinct, so orbits are unbounded). So orbits are bounded exactly when the obstruction of `Arithmetic.AffineCycle` vanishes. Example: cycle sums 0 and 1 on three positions, by evaluation. |
| [`Arithmetic.AffinePermutation`](../src/Arithmetic/AffinePermutation.agda), [`Arithmetic.CycleDecomposition`](../src/Arithmetic/CycleDecomposition.agda), [`Arithmetic.CycleDecompositionExample`](../src/Arithmetic/CycleDecompositionExample.agda) | Cornut's affine map (α x) i = x (σ i) + u i for a general permutation σ. For any map σ: `iter-formula` αᵏ x i = x (σᵏ i) + W k i with W k = αᵏ 0 the walk sum; `obstruction`: a fixed point forces W r i = 0 for every return time r; `solve`: if all cycle sums vanish, summing u forward to a base point of each cycle gives a fixed point (`path`: walk sums then depend only on the endpoint); `solutions`: fixed points are x + c with c σ-invariant; `bounded⇔`: on a cycle, k ↦ αᵏ x i is bounded iff the cycle sum vanishes; `average`: s·W r i = r·W s i for return times r, s, so α^N is translation by N times the vector of cycle averages. For injective σ on Fin n: `return-time` (pigeonhole), `global-period` (product of return times), base point = least element of the cycle with `base-σ`, `same-cycle` (base classifies cycles), `invariant⇔cycle-constant`, and `fixed-point⇔`: a fixed point exists iff every cycle sum vanishes. Example: σ = (0 1 2)(3 4). Not proved: identification of cycle averages with the Newton polygon of an isocrystal or characteristic polynomial. |
| [`Lattice.ConeProjection`](../src/Lattice/ConeProjection.agda), [`Lattice.ConeProjectionExample`](../src/Lattice/ConeProjectionExample.agda) | Projection certificates on an integral apartment. For the inner product ⟪x,y⟫ = Σ_{i<n} xᵢyᵢ on ℤⁿ: `norm-nonneg`, `norm-zero`, bilinearity, the polarization identity `expand`. `VI C x p` is the variational inequality ⟪x−p, y−p⟫ ≤ 0 for all y ∈ C. Proved from it, using ring identities and the order of ℤ only: `vi⇒closest` (p minimizes the squared distance), `vi-unique` (uniqueness on the used range), `firm` (‖p−p′‖² ≤ ⟪x−x′, p−p′⟫, firm nonexpansiveness), and for a cone (0 ∈ C, closed under doubling) `cone-orthogonal` (⟪x−p, p⟫ = 0) and `cone-bound` (⟪x,y⟫ ≤ ⟪p,y⟫). Not proved: the converse (closest ⇒ VI), which needs a dense order; Cauchy–Schwarz, hence unsquared nonexpansiveness. Example: (1,3) projected onto { y : y₁ ≤ y₀ } with p = (2,2), squared distance 2. |
| [`Arithmetic.CyclicTor`](../src/Arithmetic/CyclicTor.agda), [`Arithmetic.CyclicTorExample`](../src/Arithmetic/CyclicTorExample.agda) | Tor₁ of two cyclic groups, for arbitrary moduli. From the resolution 0 → ℤ —·m→ ℤ → ℤ/m → 0, Tor₁(ℤ/m, ℤ/n) is the kernel of multiplication by m on ℤ/n. `kernel-to`/`kernel-from`: n ∣ m·x ⟺ (n/g) ∣ x with g = gcd(m, n), by Gauss's lemma (`Data.Nat.Coprimality.coprime-divisor` after cancelling g); `multiple-bound`, `multiple-injective`, `multiple-cover`: the kernel is exactly the g multiples of n/g below n, so its order is gcd(m, n). Generalizes `Arithmetic.TorLayer`, which is the case of prime powers, and quantifies the gap of `Arithmetic.BaseChangeIntrinsic`: reducing ℤ/d modulo p loses gcd(d, p). The tensor side (ℤ/m ⊗ ℤ/n ≅ ℤ/g) is not proved here. Example: Tor₁(ℤ/6, ℤ/4) has order 2, kernel {0, 2}. |
| [`Arithmetic.PrimeDefect`](../src/Arithmetic/PrimeDefect.agda), [`Arithmetic.PrimeDefectExample`](../src/Arithmetic/PrimeDefectExample.agda) | The p-torsion defect of a Smith diagonal: `gcd-div` (p ∣ m → gcd m p ≡ p), `gcd-ndiv` (¬ p ∣ m → gcd m p ≡ 1, for p prime, from `prime⇒irreducible`), and `defect-order`: the product of the factorwise Tor orders gcd(dᵢ, p) is p^{#{i : p ∣ dᵢ}}. With `Arithmetic.CyclicTor`, which gives |Tor₁(ℤ/m, ℤ/p)| = gcd(m, p), this is the order and length of Tor₁(coker D, 𝔽_p). Primality is used only for `gcd-ndiv`. Not proved: that the count equals the drop in rank of D mod p, which needs the 𝔽_p rank theory of agda-linear-algebra. Example: (2,3,4) at p = 2 has defect 2 and order 4. |
| [`Arithmetic.TorLayer`](../src/Arithmetic/TorLayer.agda), [`Arithmetic.TorLayerExample`](../src/Arithmetic/TorLayerExample.agda) | Tor and the layer length of a cyclic p-primary module, in arithmetic form. `kernel-from`/`kernel-to`: pᵉ ∣ pᵏ·x ⟺ p^(e−k) ∣ x, so ker(pᵏ on ℤ/pᵉ) is generated by p^(e−k) (the Tor₁ term of the one-step resolution); `gcd-pow`: gcd(pᵏ, pᵉ) = p^min(k,e), the order of the cokernel, that is of ℤ/pᵉ ⊗ ℤ/pᵏ; `kernel-exponent`: e − (e − k) = min(k, e), hence `tor-order`, `tensor-order` and `tor≡tensor`: both terms have order p^min(k,e). `layer`/`layer-sum`: Σⱼ min(eⱼ, k) is the truncated sum `trunc` of the type, the quantity hypothesised by `Arithmetic.ExactSequenceSandwich.Certificate.layer`. Agreement of Tor with ⊗ is special to cyclic modules over a PID. Checked numerically in `checks/check_tor_layer.py`. Example: ℤ/2 ⊕ ℤ/4 ⊕ ℤ/8 with coefficients ℤ/4, layer length 5. |
| [`Arithmetic.KunnethLayer`](../src/Arithmetic/KunnethLayer.agda), [`Arithmetic.KunnethLayerExample`](../src/Arithmetic/KunnethLayerExample.agda) | Arithmetic shadow of the integral Künneth sequence. `pairs es fs = Σ_{i,j} min(eᵢ, fⱼ)`, the common length of M ⊗ N and Tor₁(M, N) for finite p-primary M, N; `pairs-comm` (symmetry), `pairs-cons`, `kunneth-total` (summed over all degrees the Künneth middle term has length 2 · pairs). The one-factor orders come from `Arithmetic.TorLayer`; the identification of M ⊗ N and Tor₁ with the direct sums is assumed, and checked numerically for general p-groups in `checks/check_kunneth_tor.py`. Says nothing about degrees or splitting. Example: ℤ/2 ⊕ ℤ/4 against itself, common length 5, Künneth total 10. |
| [`Arithmetic.SmithPower`](../src/Arithmetic/SmithPower.agda) | `prefix-pow`: for a square integer matrix A with Smith results `res` for all powers (`pow A m` = A^(m+1)), gₖ(A)^(m+1) ∣ gₖ(A^(m+1)) for k ≤ n, by induction from `Arithmetic.SmithProduct.prefix-mul`. Valuation form: s_k(A^m) ≥ m·s_k(A). Not proved: the semilinear product A σ(A)⋯σ^(m−1)(A); identification with the Newton type. |
| [`HN.ClosureSupermodular`](../src/HN/ClosureSupermodular.agda) | Closure operator c (monotone, extensive) on a modularly valued lattice: `∨ᶜ-upperˡ/ʳ`, `∨ᶜ-least` (c(x∨y) is the least fixed upper bound of fixed x, y); `defect`: val x + val y + (val(c(x∨y)) ∸ val(x∨y)) = val(c(x∨y)) + val(x∧y); `supermodular`: val x + val y ≤ val(x∨ᶜy) + val(x∧y). Source: closure–supermodularity lemma, Levin–Wang-Erickson §2 (Kisin degree; defect = saturation length). Not proved: the Kisin-module instance. |
| [`Arithmetic.SmithPowerValuation`](../src/Arithmetic/SmithPowerValuation.agda) | Mazur's inequality in p-adic valuations: with sₖ(X) = v_p(gₖ(X)) the sum of the k smallest Smith exponents, `exponent-mul` (sₖ(A) + sₖ(B) ≤ sₖ(AB)) and `exponent-pow` (m·sₖ(A) ≤ sₖ(Aᵐ)), from the divisibility forms of [`Arithmetic.SmithProduct`](../src/Arithmetic/SmithProduct.agda) and [`Arithmetic.SmithPower`](../src/Arithmetic/SmithPower.agda) through `Algebra.UniformizerValuation.valuation-dvd` (agda-linear-algebra). No identification of the Smith type of an iterate with a Newton type. |
| [`HN.AdjunctionStrict`](../src/HN/AdjunctionStrict.agda) | Equality cases on a strictly valued lattice: `join-strict` (val(y∨b) = val y ⇒ b ≤ y), `meet-strict` (val(y∧b) = val y ⇒ y ≤ b), `unit-strict`/`counit-strict` (closure/interior operator with val(c y) = val y ⇒ c y ≈ y), so the zero set of the unit and counit defects is the set of fixed points. `≤⇒join-eq`, `≤⇒meet-eq`: converses without strictness. |
| [`Algebra.CertifiedStage`](../src/Algebra/CertifiedStage.agda) | Correctness half of the certification claim. A `Stage` pairs a function with an input invariant, an output invariant, a preservation proof and a `Profile`; `_>>>_` composes all three at once, with `>>>-fun` and `>>>-profile` showing the composite function and profile are exactly the composites, `>>>-assoc-fun`/`>>>-assoc-profile` regrouping, `idS`, `weaken` (relax an output invariant). Executable two-stage example with a value and a work count. The profile is attached accounting, not measured from the function; only the composition of the hypotheses is proved. |
| [`Presentation.ResourceExample`](../src/Presentation/ResourceExample.agda) | Three-stage pipeline: work 127, peak 52 against an additive estimate of 102, error 4 after amplification by one stage. |
| [`Presentation.SandwichExample`](../src/Presentation/SandwichExample.agda) | The nonsplit 0 → ℤ/p → ℤ/p² → ℤ/p → 0 with inv A = inv C = (1), inv B = (2,0): the certificate is discharged for every k, and the lower bound is strict at k = 1, so the nonsplit extension sits strictly above the split one. |
| [`Presentation.SplitSandwichExample`](../src/Presentation/SplitSandwichExample.agda) | The certificate of [`Arithmetic.ExactSequenceSandwich`](../src/Arithmetic/ExactSequenceSandwich.agda) for the split extension ℤ/p → ℤ/p ⊕ ℤ/p → ℤ/p (types (1), (1), (1,1)) from [`Arithmetic.SortedMerge.split-certificate`](../src/Arithmetic/SortedMerge.agda); α ⊕ β = μ is the lower extreme (the nonsplit example has type (2,0)). |
| [`Presentation.MajorizationExample`](../src/Presentation/MajorizationExample.agda) | Computed example a = (3,1,1,1) ≼ b = (4,2,1,−1): prefix sums, excess at the breakpoints, the Legendre value at t = 2, Σaᵢ² = 12 ≤ 22 = Σbᵢ², and the sorted concatenation b ⊕ a (all by `refl`). |
| [`HN.ChainNormalForm`](../src/HN/ChainNormalForm.agda) | Lattice-level canonical chains: `normalize` removes elements whose valuation equals their successor's; `normalize-strict` (result has val x < val y between neighbours), `normalize-id` (fixes strict chains, hence idempotent), `normalize-head`. Example: [`Presentation.ChainNormalFormExample`](../src/Presentation/ChainNormalFormExample.agda) (divisors of 12). `normalize-last`: the valuation of the last element is preserved (`lastv`). HN flag profiles: see [`HN.FlagProfile`](../src/HN/FlagProfile.agda). |
| [`HN.FlagChain`](../src/HN/FlagChain.agda) | The chain a, m₁, …, m_k of an HN series is a `StrictChain` (`flag-strict`: each step is semistable, so a ≤ m and val a < val m) and is fixed by `normalize` (`flag-canonical`). |
| [`HN.FlagProfile`](../src/HN/FlagProfile.agda) | The graded rank profile (rankH i, gradeH i) of an HN series is `Reduced` (`flag-profile-reduced`: positive ranks `rank-pos`, strictly decreasing integer grades `grade-desc<`, the strict form of [`HN.GradeOrder.grade-desc`](../src/HN/GradeOrder.agda)) and fixed by [`HN.TypeNormalForm.normalize`](../src/HN/TypeNormalForm.agda) (`flag-profile-canonical`). |
| [`Finite.AbelZero`](../src/Finite/AbelZero.agda) | Equality case of [`Finite.Abel`](../src/Finite/Abel.agda): if E ≥ 0, E 0 = E n = 0, g non-increasing and Σ gⱼ(E(j+1) − Eⱼ) = 0, then (g k − g(k+1))·E(k+1) = 0 for every k (`term-zero`), so E(k+1) = 0 at each strict drop (`E-zero-at-drop`). |
| [`HN.NestedLength`](../src/HN/NestedLength.agda) | For L ≤ L′ in a modular valued lattice, Δ(S) = val(L′∧S) − val(L∧S) (length of (L′∩S)/(L∩S)): `Δ-mono` (S ≤ T ⇒ Δ S ≤ Δ T), `Δ-nonneg`, `Δ-bound` (Δ S ≤ val L′ − val L), `Δ-lip` (S ≤ T ⇒ Δ T − Δ S ≤ val T − val S: rank budget 1, so w·Δ has budget w as in [`HN.LengthBudget`](../src/HN/LengthBudget.agda)), `Δ-bot` (L = ⊥ gives val(L′∧S)). |
| [`HN.NestedBudget`](../src/HN/NestedBudget.agda) | Comparable-pair rank budget of a nested-lattice defect: `Δ-Lip` (Δ(S) = length((L′∩S)/(L∩S)) is 1-Lipschitz for the rank, both directions), `weighted-Lip` (budget w for w·Δ, so [`HN.PerturbationBound`](../src/HN/PerturbationBound.agda) and `HN.StabilityFlags…perturbation-bound` apply with Bd = w), `weighted-range`. Generalises [`HN.LengthBudget.lip-defect`](../src/HN/LengthBudget.agda) from the case L = ⊥ to an arbitrary comparable pair. The budget is 1, not length(L′/L), which bounds Δ itself. |
| [`HN.NestedPerturbation`](../src/HN/NestedPerturbation.agda) | P0.3 instantiated with a nested-lattice defect: `Δ-cong`, the perturbed degree D′ = D + w·Δ, `perturbation-Lip` (budget w for D − D′), and `bound`: dist² ≤ N²·w²·(val top − val bottom) for HN series of D and of D′, via `HN.StabilityFlags.Normalised.Result.perturbation-bound`. Supermodularity of D′ is a parameter, not derived: Δ is a difference of supermodular functions. It is automatic when L = ⊥. |
| [`HN.NestedSupermodular`](../src/HN/NestedSupermodular.agda) | Supermodularity of D + w·Δ. `meet-distributes⇒modular`, `Δ-modular` (if L and L′ meet-distribute over x ∨ y, Δ x + Δ y = Δ(x∧y) + Δ(x∨y)), `supermodular-D′` (hence D + w·Δ is supermodular for every w whenever D is, on any lattice where L and L′ meet-distribute; every distributive lattice qualifies). Counterexample, formalized in [`Presentation.NestedSupermodularFailure`](../src/Presentation/NestedSupermodularFailure.agda) (`not-supermodular`, `not-supermodular-D′`, `not-distributive`) and checked exhaustively in `experiments/nested_defect_supermodularity.py`: in M₃, the subspaces of F₂² with rank, L = a line, L′ = ⊤, x, y the other two lines give 1 + 1 > 0 + 1, so with D = 0 and w ≥ 1 supermodularity fails. For subgroups of (ℤ/p)² the hypothesis of [`HN.NestedPerturbation`](../src/HN/NestedPerturbation.agda) is therefore genuinely needed; for cyclic p-groups and divisor lattices it is automatic. |
| [`HN.AdjunctionDefect`](../src/HN/AdjunctionDefect.agda) | Quantitative adjunctions. `Counit`: for a round trip c = F∘G below the identity, monotone and rank-contracting, the defect δ y = val y − val (c y) is nonnegative (`δ-nonneg`), has comparable-pair budget 1 (`δ-Lip`) and w·δ budget w (`weighted-Lip`); `δ-zero` — where the counit is an isomorphism the defect vanishes, the precise sense in which exactness removes it. `Unit`: the dual closure-operator statement `η-Lip`. `Transport.transport`: a budget B moves along a monotone map that multiplies rank differences by at most k, giving B·k. With [`HN.PerturbationBudget.lip-add`](../src/HN/PerturbationBudget.agda)/`lip-sub`, budgets compose along sums, differences and maps. |
| [`HN.BudgetedMap`](../src/HN/BudgetedMap.agda) | Resource-aware transport. A `Budgeted` map is monotone with a `Profile` whose `lip` bounds how it stretches rank on comparable pairs. `_>>>_` composes maps with profile `p ∙ q` and factor `lip q · lip p`; `transport-lip` moves a rank budget B on a degree along the map to B · lip. Ties the error-amplification law of [`Algebra.CertifiedChain.chain-lip`](../src/Algebra/CertifiedChain.agda) to the perturbation budgets of [`HN.NestedBudget`](../src/HN/NestedBudget.agda). The profile is attached accounting; the rank bound is a hypothesis of each map. |
| [`HN.MeetJoinAdjunction`](../src/HN/MeetJoinAdjunction.agda) | A concrete adjunction for the defect calculus. Coreflection y ↦ y ∧ b (`∧-mono`, `∧-contract` by the modular law) and reflection y ↦ y ∨ b (`∨-mono`, `∨-contract`, from the rank identity and monotonicity of val(·∧b)) instantiate [`HN.AdjunctionDefect.Counit`](../src/HN/AdjunctionDefect.agda) and `.Unit`: counit defect val y − val(y∧b) and unit defect val(y∨b) − val y have budget 1 and vanish exactly on the reflective parts (`meet-defect-zero` for y ≤ b, `join-defect-zero` for b ≤ y). The cost is rank. |
| [`Presentation.BaseChangeDefect`](../src/Presentation/BaseChangeDefect.agda) | The counit and unit defects of [`HN.MeetJoinAdjunction`](../src/HN/MeetJoinAdjunction.agda) in the divisor lattice of p^a q^b (val = a + b) with c = (1,1): δ(3,2) = 3, η(3,2) = 0, δ(0,0) = 0, η(0,0) = 2 by evaluation; δ vanishes at c and η vanishes at c. Abstract valued-lattice model; no module-theoretic base change. |
| [`Arithmetic.ProfileDomination`](../src/Arithmetic/ProfileDomination.agda) | Profile-retaining perturbation bounds. Componentwise domination α ≤* β implies every scalar statement used elsewhere: `≤*⇒prefix`, `≤*⇒deg`, `≤*⇒excess`, `≤*⇒trunc`, with `≤*-trans` and `≤*-length`. `prefix-not-componentwise`: α = (1,1), β = (2,0) are majorization-comparable but not componentwise, so the orders stay distinct. `ProfileBudget`: from inclusions of the quotients for S ⊆ T, `degree-mono` and `degree-bound` recover the length statements of [`HN.NestedLength`](../src/HN/NestedLength.agda), while `prefix-bound`, `excess-bound` and `trunc-bound` keep the whole invariant-factor profile. The module-theoretic inclusions are a certificate, as in [`Arithmetic.ExactSequenceSandwich`](../src/Arithmetic/ExactSequenceSandwich.agda). |
| [`Arithmetic.SmithType`](../src/Arithmetic/SmithType.agda) | Matrix-to-profile bridge: from a derivation of [`Integer.Smith.Smith`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Integer/Smith.agda) (agda-linear-algebra), `factors` extracts the positive invariant factors d₁, …, d_r and `factors-chain` proves consecutive divisibility dᵢ ∣ dᵢ₊₁, using that the pivot of a Smith form is its (0,0) entry. Supplies the per-module profile data of [`Arithmetic.ProfileDomination.ProfileBudget`](../src/Arithmetic/ProfileDomination.agda) and [`Arithmetic.ExactSequenceSandwich.Certificate`](../src/Arithmetic/ExactSequenceSandwich.agda) from an actual matrix; the exactness input of those records is not a statement about one matrix and stays a hypothesis. `AtPrime`: the type at a supplied prime p = q + 2 — `valuations` (v_p of each invariant factor by `NumberTheory.Valuation.valuation`, repeated division by the supplied p, no factorization of n and no primality of p), `type` (their decreasing sort), `type-decreasing`, `type-nonneg`. |
| [`Arithmetic.SmithPAdic`](../src/Arithmetic/SmithPAdic.agda) | The p-adic profile of a Smith form is increasing. `profile` computes v_p of each positive invariant factor with `NumberTheory.IntegerValuation.valuation` (repeated division by the supplied p = q + 2; no prime factorization of the factors); `pivot-chain` and `profile-increasing` turn d₁ ∣ d₂ ∣ ⋯ into v_p(d₁) ≤ v_p(d₂) ≤ ⋯ by `valuation-dvd`; `profile-agrees` identifies it with [`Arithmetic.SmithType.AtPrime.valuations`](../src/Arithmetic/SmithType.agda). The list is the p-primary exponent list of the invariant factors; that it is the type of the cokernel as a module is separate. |
| [`Arithmetic.TruncatedLatticePair`](../src/Arithmetic/TruncatedLatticePair.agda) | Pairs of diagonal lattices ⊕ tᶠ⁽ⁱ⁾R in R^k, R = F_q[t]/(tⁿ): relative position `rel f f′ = f′ − f` ∈ ℤ^k, `rel-total` (Hodge degree = total f′ − total f), `rel-split` (difference of the two indices to the intersection), `total-≤` and `hodge-bounded` (precision n gives degree ≤ k·n), worked example with degree −1. Numerical model of lattice pairs with a common adapted basis; Smith normal form over R is not constructed. |
| [`Presentation.LatticePairSmithBridge`](../src/Presentation/LatticePairSmithBridge.agda) | Bridge from the algorithm to the model: the chain-ring Smith form of M = [[t,t²],[0,t]] over F₂[t]/(t³) (agda-linear-algebra `Algebra.ChainSmith`) has diagonal exponents (1,1) under a tabulated valuation; with the standard lattice (0,0), [`Arithmetic.TruncatedLatticePair.rel-total`](../src/Arithmetic/TruncatedLatticePair.agda) gives Hodge degree 2 = `total` of the exponents. The valuation is tabulated; module length is `total` by definition, not proved. |
| [`Presentation.LatticePairSeriesBridge`](../src/Presentation/LatticePairSeriesBridge.agda) | The same bridge over the general ring F₂[X]/(X³): Smith form from `Algebra.TruncatedSeriesSmith` (agda-linear-algebra) and valuation `Polynomial.TruncatedChain.val` (agda-polynomial-algebra) replace the tabulated ring and valuation. Exponents of M = [[X, X²], [0, X]] are (1, 1) by evaluation; `rel-total` gives the Hodge degree. `missing≡exps`: the exponent of each diagonal entry is the number of monomials Xᵏeᵢ outside its ideal (`Polynomial.TruncatedChain.outside-total`). `length≡total`: the K-dimension of R²/M·R² is Σᵢ exps i, by `Algebra.TruncatedSeriesLength` (K-linear coordinates on the quotient, indexed by a set in bijection with `Fin (Σᵢ val dᵢ)`). |
| [`Presentation.NestedDefectRegression`](../src/Presentation/NestedDefectRegression.agda) | Divisor lattice (exponent vectors, val = length), nested pair L = (1,0) ≠ ⊥ ⊂ L′ = (1,1): `ν≡ind` (Δ_{L,L′}(x) = min(1,x₁)); `strict` valuation; separable degrees `Dw` (`Dw-super`); HN series `series₃` (D = 3ν+κ, breakpoints (0,1), (1,1)) and `series₁` (D′ = ν+3κ, breakpoints (1,0), (1,1)); `flags-differ`. The HN filtration changes with the defect weights. |
| [`HN.GradeSegment`](../src/HN/GradeSegment.agda) | Abstract lemma: if grades of a flag are constant (γ) on pieces p..p+k−1, grade matching (`gm`), the cell identity and monotone increments hold, then Σᵢ gradeᵢ·Uᵢ(x) − (same at F_p) = γ·(R x − R F_p) on F_p ⊑ x ⊑ F_{k+p} (`segment`). |
| [`HN.SemistableInterval`](../src/HN/SemistableInterval.agda) | Converse of [`HN.Variational`](../src/HN/Variational.agda), second half: for a minimiser, on a constant-grade stretch starting on the HN polygon, the polygon is a line (`polygon-segment`) and N(D x − D F_p) ≤ γ(ρx − ρF_p) for F_p ≤ x ≤ F_{k+p} (`semistable-interval`). Needs only grade matching, `E-nonneg` and `HN.NestedLength.Δ-mono`. |
| `HN.StabilityFlags.Normalised.Result.perturbation-bound` | For `Δ = D₁−D₂` rank-Lipschitz with budget `Bd`: `dist² ≤ N²·Bd²·rank`, `rank = val(Fc₁ n₁) − val a` (discharges `lipschitz-bound`; no common apartment). Instance: `Presentation.F2StabilityExample.perturbation-F₂` (`2 ≤ 200`). |
| [`HN.Apartment`](../src/HN/Apartment.agda) | Common apartments: `select` (Σ [c=j]xⱼ = x_c), `Reindex.cells-to-atoms` (Σᵢⱼ mᵢⱼ F(i,j) = Σ_k F(ι k, κ k) when m counts atoms), `id-to-atoms`; `Bound.apartment-bound`: stability inequality + Δ additive over atoms ⇒ `dist² ≤ N²·Σδ_k²`. Hypotheses are those of one pair of flags with a common atom basis; they fail for general pairs. |
| [`Filtration.Apartment`](../src/Filtration/Apartment.agda) | Euclidean geometry of filtrations on one apartment (weights `f : atoms → ℤ`, multiplicities `μ`): `polarization`, `d2-comm`, `d2-nonneg`, `d2-zero` (separation on `μ_k > 0`), `ip-add` (pairing concavity as equality for `⊞`), `d2-scale`, `d2-shift`, `stewart` (`σ·Q = σ(t d²(f,g)+s d²(f,h)) − st d²(g,h)`; `s=t=1` is the CAT(0) midpoint inequality, with equality on an apartment). Not claimed for triples without a common apartment. |
| [`HN.GradeOrder`](../src/HN/GradeOrder.agda) | `grade-desc`: the integer grades `(N/rᵢ)dᵢ` of an HN series are non-increasing while `i+1 < length`; `gradeC` is the non-increasing clamped extension (`gradeC-desc`, `gradeC-agree`). |
| [`HN.Rescale`](../src/HN/Rescale.agda) | An HN series for D is an HN series for c·D (c = k+1 > 0): `scale`, `scale-top`; breakpoints, length and denominator preserved (`chainT`, `lenT`, `denomT`), grades multiplied by c (`gradeT`). |
| [`HN.TateTwist`](../src/HN/TateTwist.agda) | Tate twists as slope translations. For D′ x = D x + n·ρ x (ρ = rank, modular): `cong′`, `super′` (D′ supermodular), `twist-G` (the cross-multiplied slope defect is unchanged when the slope p/q becomes (p + n q)/q), `twist-max`/`untwist-max`, `dg-twist` (dg′ = dg + n·rk) and `twist-semistable`/`untwist-semistable` (semistability of [a,b] is invariant, slope translated by n). A reindexing of slopes in the abstract valued-lattice model; not a statement about φ-modules or Hodge–Pink structures. |
| [`HN.WeakAdmissibility`](../src/HN/WeakAdmissibility.agda) | Weak admissibility as degree-zero semistability, for Hodge and Newton degrees tH, tN with D = tH − tN: `WeaklyAdmissible a b` (tH x − tH a ≤ tN x − tN a on [a,b], equality at b) is equivalent to `Max a b 0 1` plus D b − D a = 0 (`weakly-admissible⇒`, `weakly-admissible⇐`, `total-degree`). Finite lattice shadow of the Hartl–Pink definition; nothing about φ-modules or filtrations. |
| [`HN.WeakAdmissibilityTwist`](../src/HN/WeakAdmissibilityTwist.agda) | A twist of the Hodge degree, tH′ = tH + n·rank, moves the weakly admissible slope from 0 to −n: `twist-weakly-admissible` (weak admissibility of (tH′, tN) on [a,b] gives `Max a b (−n) 1` and D b − D a = −n · rank for D = tH − tN), from [`HN.WeakAdmissibility`](../src/HN/WeakAdmissibility.agda) and [`HN.TateTwist.twist-max`](../src/HN/TateTwist.agda); `D≡`, `G-pointwise` identify the twisted pair's degree with the twist of D. The converse is `twist-weakly-admissible⇐`, so the statement is an equivalence. |
| [`HN.StabilityFlags`](../src/HN/StabilityFlags.agda) | `Main.Both.stability`: for HN series h₁, h₂ of D₁, D₂ over [a,b], `d²(F₁,F₂) ≤ ID_{K₁−K₂}(F₁) − ID_{K₁−K₂}(F₂)` (from [`HN.Objective`](../src/HN/Objective.agda) twice, `Polarization.D2-transpose`, joint-grade symmetry `Sym.m-sym`). `Normalised.Result.stability`: with common denominator N = N₁N₂, `dist² ≤ N·(ID_{D₁−D₂}(F₁, gg₁) − ID_{D₁−D₂}(F₂, gg₂))` on the original chains; `lipschitz-bound`; `Denominator.denom-suc`. |
| [`Presentation.F2StabilityExample`](../src/Presentation/F2StabilityExample.agda) | Two degrees on the subspaces of F₂² with HN flags 0⊂A⊂F₂² and 0⊂B⊂F₂²: `dist² = 2`, bound `4`, both by `refl`; `stability-F₂`.; `apartment-F₂`: atoms e₁, e₂, δ = (2, −2), `dist² ≤ N²Σδ² = 8`. |
| [`HN.WeightedDegree`](../src/HN/WeightedDegree.agda) | For a modular ℕ-valuation, `Core.meet-super` proves supermodularity of x ↦ val (x ∧ b). `Dℕ-super` and `Dμ-super` extend this to natural weights. Combine `HN.PerturbationBudget.Budget.lip-Dμ` with `HN.PerturbationBound.Pairs.pair-bound` for a rank-distance Lipschitz bound with constant Σw. |
| [`HN.ApproximateOrder`](../src/HN/ApproximateOrder.agda) · [Examples](../src/HN/ApproximateOrderExample.agda) | For supermodular integer degree and modular rank, two local optimality bounds imply `(y − x) rel(X,Y) ≤ e + f` (`Scores.bound`). With strict rank and `x ≤ y`, total error below the gap forces `X ≤ Y` (`Scores.inclusion`). |
| [`Lattice.Opposition`](../src/Lattice/Opposition.agda), [`Lattice.Splitting`](../src/Lattice/Splitting.agda) (+ examples) | Opposition ⇔ vanishing quadratic defect; reflected moments, equal norms, negative pairing; splitting defect `δ ≥ 0`, zero iff split (strict valuation). |
| [`Tensor.RankOne`](../src/Tensor/RankOne.agda) (+ example) | Coordinate-exchange criterion for rank one over a field: pure tensors satisfy it; an exchange-closed tensor is zero or an explicit product, found by finite pivot search. |
| [`Optimize.M3Orbit`](../src/Optimize/M3Orbit.agda), [`HN.M3EqualExample`](../src/HN/M3EqualExample.agda), [`HN.M3Example`](../src/HN/M3Example.agda), [`Lattice.ApproxLiftExample`](../src/Lattice/ApproxLiftExample.agda), [`Lattice.ExponentVectorsExample`](../src/Lattice/ExponentVectorsExample.agda), [`Lattice.M3Example`](../src/Lattice/M3Example.agda), [`Lattice.MapsExample`](../src/Lattice/MapsExample.agda), [`Lattice.OppositionExample`](../src/Lattice/OppositionExample.agda), [`Lattice.PairingMonotoneExample`](../src/Lattice/PairingMonotoneExample.agda), [`Lattice.SplittingExample`](../src/Lattice/SplittingExample.agda), [`Lattice.ValuedExample`](../src/Lattice/ValuedExample.agda), [`Presentation.F2Example`](../src/Presentation/F2Example.agda) | Examples on M₃ and F₂²: orbit objective, HN series, joint grades, objective gap (pair = −1, ID = −3, D2 = 17, J(F)−J(H) = 21 = 17 + 2·2). |

## Linear presentations and relations

| Module | Result |
|---|---|
| [`Presentation.Subspace`](../src/Presentation/Subspace.agda), [`Presentation.Join`](../src/Presentation/Join.agda), [`Presentation.JoinDimension`](../src/Presentation/JoinDimension.agda), [`Presentation.KernelRestriction`](../src/Presentation/KernelRestriction.agda), [`Presentation.RankZero`](../src/Presentation/RankZero.agda) | Lattice of kernel-presented subspaces; meet = stack, join via annihilator; dimension of join; `nullity [R;S] = nullity (S·K_R)`. |
| [`Presentation.Image`](../src/Presentation/Image.agda), [`Presentation.Duality`](../src/Presentation/Duality.agda) | Image–annihilator duality `z ∈ col J ⇔ N z = 0`; annihilator duality for pp-images. |
| [`Presentation.Compose`](../src/Presentation/Compose.agda) | Elimination of the intermediate variable: `project`, `reconstruct` (mutual implication, not equivalence of witnesses). |
| [`Presentation.SignedDuality`](../src/Presentation/SignedDuality.agda) | Signed dual `D(R) = {(u,v) \| ∀(x,y)∈R. x·u = y·v}` of `R = ker[A B]`: `D(R)` is the image `(Aᵀλ, −Bᵀλ)` (`dual-sound`, `dual-complete`); `D(D(R)) = R`; `D(id) = id`; `Presentation.SignedComposition`: `D(S∘R) = D(S)∘D(R)`; `Presentation.SignedDualityExample`: F₃ sign check; `Presentation.SignedParallel`: `D(R₁∥R₂)`. |
| [`Presentation.BlockRank`](../src/Presentation/BlockRank.agda) | `rank P + rank R ≤ rank [[0 R]; [P Q]]` for block-triangular matrices (two-step case of the block-diagonal rank bound). |
| [`Presentation.GradedRank`](../src/Presentation/GradedRank.agda), [`Presentation.GradedDimension`](../src/Presentation/GradedDimension.agda) | Staircase rank bound for any number of grades; `nullity H = rank(π·K_H) + nullity[H;π]`. |
| [`Arithmetic.GhostLift`](../src/Arithmetic/GhostLift.agda), [`Arithmetic.GhostLiftExample`](../src/Arithmetic/GhostLiftExample.agda) | `p^L ∣ w_m(x) − w_m(y)` when `p ∣ x_i − y_i` for `i < L ≤ m+1`; `p^(j+1) ∣ a−b ⇒ p^(j+2) ∣ aᵖ−bᵖ`. |
| [`Group.SuccessiveObservations`](../src/Group/SuccessiveObservations.agda), [`Group.SuccessiveObservationsExample`](../src/Group/SuccessiveObservationsExample.agda) | ` \| im(f,g) \| = \| im f \| · \| g(ker f) \| ` for homomorphisms of finite groups. |
| [`Group.ImageInequality`](../src/Group/ImageInequality.agda) | `Composition.image-factors` counts the image of f via the kernel of g restricted to that image. `image-inequality` bounds the product of the image sizes by the size of the intermediate group times the image size of the composite. |
| [`Group.ExactIndex`](../src/Group/ExactIndex.agda) | `Extension.product` enumerates the middle group from the kernel and quotient. `kernel-order` recovers the kernel by filtering finite representatives. |
| [`Group.ImageQuotient`](../src/Group/ImageQuotient.agda), [`Group.IndexSequence`](../src/Group/IndexSequence.agda) | `source-sequence` and `target-sequence` construct the two [index sequences](ATG-TEXTBOOK.md#why-lattice-indices-need-a-kernel-correction) for composable homomorphisms into abelian groups. |
| [`Arithmetic.IndexCorrection`](../src/Arithmetic/IndexCorrection.agda), [`Arithmetic.IndexCorrectionExample`](../src/Arithmetic/IndexCorrectionExample.agda) | `Indices.index-law` and `Indices.length-law` compute the kernel correction from three finite quotient presentations. `kernel-index` computes 2 for diag(2,3) followed by [0,5]. |
| [`Arithmetic.WeightedPolynomial`](../src/Arithmetic/WeightedPolynomial.agda), [`Arithmetic.WeightedPolynomialExample`](../src/Arithmetic/WeightedPolynomialExample.agda), [`Arithmetic.WeightedPolynomialTaylor`](../src/Arithmetic/WeightedPolynomialTaylor.agda) (`coeff-taylor`, `kernel⇒divides`, `vanishing-divisible`) | `vanishing-polynomial`: `m < n` gives a primitive polynomial of degree ≤ t with vanishing Hasse observations of orders `< m` at `x`. |
| [`Arithmetic.SymmetricPower`](../src/Arithmetic/SymmetricPower.agda), [`Arithmetic.SymmetricPowerExample`](../src/Arithmetic/SymmetricPowerExample.agda), [`Arithmetic.HomogeneousSubstitution`](../src/Arithmetic/HomogeneousSubstitution.agda), [`Arithmetic.PolynomialBounds`](../src/Arithmetic/PolynomialBounds.agda) | `Symⁿ I = I` and `Symⁿ(AB) = Symⁿ A · Symⁿ B` over any commutative ring (`sym-id`, `sym-comp`); multiplicativity of homogeneous substitution; degree and valuation bounds of products; numerical checks of the determinant identity over ℤ. |
| [`Arithmetic.SymmetricPowerTriangular`](../src/Arithmetic/SymmetricPowerTriangular.agda), [`Arithmetic.SymmetricPowerDeterminantRegular`](../src/Arithmetic/SymmetricPowerDeterminantRegular.agda), [`Arithmetic.SymmetricPowerDeterminantGeneral`](../src/Arithmetic/SymmetricPowerDeterminantGeneral.agda), [`Arithmetic.SymmetricPowerHom`](../src/Arithmetic/SymmetricPowerHom.agda), [`Arithmetic.SymmetricPowerDeterminant`](../src/Arithmetic/SymmetricPowerDeterminant.agda) | Triangularity and diagonal of `Symⁿ A` when `c = 0` or `b = 0`; `det Symⁿ A = (det A)^(n(n+1)/2)` when `a` is regular (fraction-free elimination), then for every 2×2 matrix over every commutative ring (`SymmetricPowerDeterminantGeneral.det-sym`): apply the regular case to `A + X·e₁₁` over `R[X]` and specialise by the constant-term homomorphism (`Symⁿ` and `det` commute with ring homomorphisms). `SymmetricPowerDeterminant` is the case R = ℤ. |
| [`Arithmetic.SymmetricPowerDivisibility`](../src/Arithmetic/SymmetricPowerDivisibility.agda) | `ξ ∣ b ⟹ ξ^(j∸i) ∣ (Symⁿ A)ᵢⱼ` and `ξ ∣ c ⟹ ξ^(i∸j) ∣ (Symⁿ A)ᵢⱼ` over any commutative ring, with explicit quotients. |
| [`Arithmetic.WeightedBasis`](../src/Arithmetic/WeightedBasis.agda), [`Arithmetic.WeightedBasisOptimal`](../src/Arithmetic/WeightedBasisOptimal.agda), [`Arithmetic.WeightedBasisConverse`](../src/Arithmetic/WeightedBasisConverse.agda), [`Arithmetic.WeightedBasisExample`](../src/Arithmetic/WeightedBasisExample.agda) | Fraction-free Cramer identity; `exchange-optimal`: one-row exchange certificate ⇒ `score C ≤ score X` (p prime, weights in ℕ); converse: `score⇔exchange`, `one-row-optimal`. |
| [`Presentation.Fibre`](../src/Presentation/Fibre.agda) | Witness count `q^nullity(M)` or 0 (`contraction`). In characteristic p the weighted count may vanish while the composite is inhabited. |
| [`Relation.Witness`](../src/Relation/Witness.agda), [`Relation.Multiplicity`](../src/Relation/Multiplicity.agda) | Associativity, unit laws and interchange as isomorphisms of witness types; parallel multiplicity is the Kronecker product. |
| [`Relation.Difunctional`](../src/Relation/Difunctional.agda), [`Tensor.RelationRank`](../src/Tensor/RelationRank.agda) | Difunctional relations are class-equality; flattening rank = number of classes. |
| [`Group.CodeCut`](../src/Group/CodeCut.agda) | Subgroups of `A×B` are difunctional; fibres are cosets of `K_A`, `K_B`; `n· \| C \| = \| X \| · \| Y \| `. |
| [`Group.SubgroupRank`](../src/Group/SubgroupRank.agda), [`Group.SubgroupRankExample`](../src/Group/SubgroupRankExample.agda) | Flattening rank of a subgroup indicator is `n = \| X \|  \| Y \| / \| C \| ` over every field; example `ℤ/4ℤ`, `C = {y = 2x}`, `F₂`. |

## Integer arithmetic

| Module | Result |
|---|---|
| [`Arithmetic.ProjectionWidth`](../src/Arithmetic/ProjectionWidth.agda), [`Arithmetic.ProjectionWidthExample`](../src/Arithmetic/ProjectionWidthExample.agda) | `width-perimeter`: for integers x, y, z, 2 · (max − min) = ∣x − y∣ + ∣y − z∣ + ∣z − x∣ in ℤ (both sides are invariant under swaps; the sorted case telescopes). `width-sum`, `triple-sum`, `projection-sum`: the summed identity over a finite list of triples, or of integer projections π : P → ℤ of one triangle. Integer specialization of `twice_range_of_three` in [TriangleWidth.lean](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/TriangleWidth.lean#L35-L38), the one-direction step for triangles in the proof of Theorem 5.3, [§5.2](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25). Not formalized: sphere integration and the mean-width normalization; a finite list of directions does not give the Euclidean perimeter. Examples: (−2, 1, 4) gives 2 · 6 = 3 + 3 + 6; tied triples; the triangle (0,0), (3,0), (0,4) under four projections. |
| [`Arithmetic.Profile`](../src/Arithmetic/Profile.agda), [`Arithmetic.Domination`](../src/Arithmetic/Domination.agda), [`Arithmetic.Matching`](../src/Arithmetic/Matching.agda), [`Arithmetic.Hall`](../src/Arithmetic/Hall.agda), [`Arithmetic.HallGeneral`](../src/Arithmetic/HallGeneral.agda), [`Arithmetic.Tensor`](../src/Arithmetic/Tensor.agda), [`Arithmetic.TailCount`](../src/Arithmetic/TailCount.agda) | Cumulative profiles, domination `⊴[r]`, divisibility matchings, Hall's criterion (sorted and unsorted), tensor-product profiles, tail counts. |
| [`Arithmetic.PrimitiveKernel`](../src/Arithmetic/PrimitiveKernel.agda) | A `t×s` integer matrix with `t<s` has a kernel vector whose coordinates have no common divisor but ±1 (via [`Integer.Smith`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Integer/Smith.agda)). |
| [`Arithmetic.DiagonalNecessity`](../src/Arithmetic/DiagonalNecessity.agda) | `diag(p^a) = L·diag(p^b)·R` over ℤ (p ≥ 2) implies `#{aᵢ<k} ≤ #{bⱼ<k}`. |
| [`Arithmetic.Positions`](../src/Arithmetic/Positions.agda), [`Arithmetic.MatchingInjection`](../src/Arithmetic/MatchingInjection.agda) | A matching `as ⇝′ S` is an injection σ of positions with `S[σ i] ≤ as[i]` (reinsertion by `up`/`down`, the ℕ form of `punchIn`/`punchOut`). |
| [`Arithmetic.DiagonalSufficiency`](../src/Arithmetic/DiagonalSufficiency.agda), [`Arithmetic.DiagonalCriterion`](../src/Arithmetic/DiagonalCriterion.agda) | Injection σ gives explicit `L`, `R`; `cum as k ≤ cum S k ∀k` ⇔ restriction, with the copy-cost form `as ⊴[r] S`. |
| [`Arithmetic.DiagonalRestriction`](../src/Arithmetic/DiagonalRestriction.agda), [`Arithmetic.DiagonalTensor`](../src/Arithmetic/DiagonalTensor.agda) | The same criterion for [`Tensor.Restriction.Restricts`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Tensor/Restriction.agda) of diagonal tensors: order 2, then every order ≥ 2 (sufficiency also at order 1), with copy-cost form. |
| [`Arithmetic.SmithResidue`](../src/Arithmetic/SmithResidue.agda) | Smith columns with `q ∣ dᵢ` form an independent family (mod p) in the locus `{w \| A w ≡ 0 mod q}`. |
| [`Arithmetic.ModularFibre`](../src/Arithmetic/ModularFibre.agda) | For D = UAV with U and V invertible over ℤ, `Transport.to-diagonal` sends AX ≡ Y mod q to D(V⁻¹X) ≡ UY mod q. `from-diagonal` multiplies by V. Both round trips recover X entrywise. |
| [`Arithmetic.ScalarImage`](../src/Arithmetic/ScalarImage.agda), [`Arithmetic.PrimePowerImage`](../src/Arithmetic/PrimePowerImage.agda) | `period` classifies equal outputs of multiplication by d modulo p^k. For prime p and d of valuation a, `Nonzero.covers` and `Nonzero.unique` index the image by Fin (p^(k ∸ a)). `Zero` uses Fin 1. |
| [`Arithmetic.MatrixImage`](../src/Arithmetic/MatrixImage.agda), [`Arithmetic.SmithImage`](../src/Arithmetic/SmithImage.agda) | `smith-image` enumerates exactly p^(excess a k) output classes for any rectangular integer matrix modulo p^k. `precision-step` gives the growth factor. See the [proof and example](ATG-TEXTBOOK.md#counting-integer-matrix-images-checked). |
| [`Arithmetic.ScalarFibre`](../src/Arithmetic/ScalarFibre.agda), [`Arithmetic.MatrixFibre`](../src/Arithmetic/MatrixFibre.agda), [`Arithmetic.SmithFibre`](../src/Arithmetic/SmithFibre.agda) | `smith-fibre` enumerates p^(nk − excess a k) input classes in every inhabited fibre of an n-column matrix. `image-times-fibre` gives the total (p^k)^n. |
| [`Arithmetic.DeterminantBudget`](../src/Arithmetic/DeterminantBudget.agda) | `Σ aᵢ ≤ Σ_{j<N} δⱼ` from residue-locus bounds. |
| [`Arithmetic.SmithDeterminant`](../src/Arithmetic/SmithDeterminant.agda), [`Arithmetic.SmithValuation`](../src/Arithmetic/SmithValuation.agda), [`Arithmetic.SmithBudget`](../src/Arithmetic/SmithBudget.agda), [`Arithmetic.SmithValuationExample`](../src/Arithmetic/SmithValuationExample.agda) | `det A = ±∏ dᵢ`; for prime p and `det A ≠ 0`, `v_p(det A) = Σ v_p(dᵢ)`; `v_p(det A) ≤ Σ δⱼ`. Example: Smith diagonal (2, 6, 12), `v₂ = 4`. |
| [`Arithmetic.DeterminantRowPower`](../src/Arithmetic/DeterminantRowPower.agda) | `b^eᵢ` dividing row `i` gives `b^(Σeᵢ) ∣ det M`. |
| [`Arithmetic.WeightedCutoff`](../src/Arithmetic/WeightedCutoff.agda), [`Arithmetic.WeightedKernel`](../src/Arithmetic/WeightedKernel.agda), [`Arithmetic.WeightedKernelExample`](../src/Arithmetic/WeightedKernelExample.agda) | Weighted inequality ⇒ least cutoff with more columns than rows ⇒ primitive kernel vector with triangular support; example returns `(−1, 1, 0)` at cutoff 0. |
| [`Arithmetic.DeterminantGrading`](../src/Arithmetic/DeterminantGrading.agda), [`Arithmetic.DeterminantValuation`](../src/Arithmetic/DeterminantValuation.agda) | Graded determinant bound `det-grade` for any filtration (degree or valuation), balanced-inequality form, and `p^K ∣ det A` from permutation-term valuations; generalizes `DeterminantRowPower`. |
| [`Arithmetic.IntegerFermat`](../src/Arithmetic/IntegerFermat.agda), [`Arithmetic.IntegerDwork`](../src/Arithmetic/IntegerDwork.agda) | `fermat`: `p ∣ a^p − a` over ℤ; `dwork-iff`, `dwork-complete`, `ghost-injective`, `round-trip`: integer Dwork criterion with unique coordinates (textbook §24). |
| [`Arithmetic.TruncatedInverse`](../src/Arithmetic/TruncatedInverse.agda), [`Arithmetic.HermiteInterpolation`](../src/Arithmetic/HermiteInterpolation.agda) | `inverse-mod`: inverses modulo `Xⁿ`; `hermite`: jets of any data attained at degree `< Σ mᵢ` for separated nodes (textbook §25). |
| [`Arithmetic.ExteriorSquare`](../src/Arithmetic/ExteriorSquare.agda), [`Arithmetic.ExteriorSquareComposition`](../src/Arithmetic/ExteriorSquareComposition.agda), [`Finite.SumRing`](../src/Finite/SumRing.agda) | `∧²B = I` iff `B = cI`, `c² = 1` (n ≥ 3); `wedge²-mul`: `mn (A·B) i k j l = Σ_{r<s} mn A i k r s · mn B r s j l` over any commutative ring (2×2 Cauchy–Binet); `split-pairs`: double sums of diagonal-vanishing functions reduce to pairs `r < s`. |
| [`Arithmetic.MultilinearAct`](../src/Arithmetic/MultilinearAct.agda) | `zeta-act`, `mobius-act`: the coefficient↔evaluation transforms of `Polynomial.MultilinearTransform` (agda-polynomial-algebra) are [`Tensor.Finite.act`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Tensor/Finite.agda) of the 2×2 matrices `[[1,0],[1,1]]` and `[[1,0],[−1,1]]` on every leg, over any commutative ring. |
| [`Arithmetic.TensorInterpolation`](../src/Arithmetic/TensorInterpolation.agda) | `act-iso`, `act-iso′`: if a d×d matrix L has a two-sided inverse N then `act (L,…,L)` on tables over [d]ⁿ is inverted by `act (N,…,N)` (from `act-comp`, `act-id`). `Arithmetic.MultilinearAct.zeta∘mobius-act` recovers the zeta/Möbius round trip from it (d = 2). Hermite/Vandermonde local maps are the intended instances. |
| [`Arithmetic.GradedMap`](../src/Arithmetic/GradedMap.agda) | Associated graded of a filtration-preserving matrix over a commutative semiring: `gr-I`, `·-preserves`, `gr-·` (gr(A·B) = gr A · gr B), `gr-inverse` (A·B = I with A, B preserving ⇒ gr A · gr B = I). |
| [`Arithmetic.SquareInverse`](../src/Arithmetic/SquareInverse.agda) | `right⇒left`: a right inverse of an injective square matrix over a commutative semiring is a two-sided inverse (no determinant). Used by [`Arithmetic.VandermondeInverse.NV`](../src/Arithmetic/VandermondeInverse.agda). |
| [`Arithmetic.VandermondeInverse`](../src/Arithmetic/VandermondeInverse.agda) | The Vandermonde matrix `V i k = aᵢᵏ` at nodes with pairwise unit differences has an explicit two-sided inverse `N` (`VN`, `NV`; interpolation from `Polynomial.UnitNodeInterpolation`, injectivity from `Polynomial.UnitNodeVanishing`), over any commutative ring. `grid-iso`: the n-fold tensor evaluation at the grid aⁿ is inverted by the n-fold coefficient map ([`Arithmetic.TensorInterpolation`](../src/Arithmetic/TensorInterpolation.agda)). |
| [`Arithmetic.HermiteMatrix`](../src/Arithmetic/HermiteMatrix.agda) | The Hermite jet matrix `J (i,j) k = coeff (taylor aᵢ Xᵏ) j` on s unit-separated nodes with common multiplicity r has an explicit two-sided inverse `N` (`JN` from `HermiteInterpolation.hermite-jobs`, `J-inj` from `Polynomial.JetVanishing.zero-of-jets`, `NJ` from `SquareInverse.right⇒left`); `grid-iso` gives the n-fold tensor map. r = 1 is `VandermondeInverse`. |
| [`Arithmetic.MixedRadixJets`](../src/Arithmetic/MixedRadixJets.agda) | Jet matrix `Φ` of the mixed-radix basis `G^u X^v` at unit-separated nodes with multiplicity r: block lower-triangular for the order/power level (`triangular`), diagonal blocks are unit-scaled Vandermonde matrices (`diag-injective`); hence vanishing jets of order below N force the coefficients of power below N to vanish, in one variable (`jets-injective-below`) and two variables for total order (`bivariate-injective-below`, via [`LinearAlgebra.LevelTriangularTensor`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/LevelTriangularTensor.agda)), and in any number k of variables for total order (`jets-power-injective-below`, via the Kronecker power [`LinearAlgebra.LevelTriangularPower.power-injective-below`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/LevelTriangularPower.agda)). Footprint-injectivity step of the multiplicity-code rank formula. |
| [`Arithmetic.MultiplicityPairing`](../src/Arithmetic/MultiplicityPairing.agda) | Multivariate form of Theorem 5.6 (orthogonality half) of Camps Moreno et al. (doi:10.1007/s10623-026-01812-2): the one-variable Hankel matrix H e e′ = Λ(X^{e+e′}) factors as Jᵀ·(M·J) through the jets of monomials and the block-diagonal Leibniz weights M (`pairing-factor`, using `Polynomial.AntiDiagonalSum.anti-diagonal`); [`LinearAlgebra.TensorPairing`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/TensorPairing.agda) gives Kronecker powers and vanishing thresholds, hence `box-orthogonality`: for n variables, f of total degree < k and g of total degree ≤ n(D−1) − k, the jets of f are orthogonal to the M^{⊗n}-transformed jets of g. |
| [`Arithmetic.JetFrobenius`](../src/Arithmetic/JetFrobenius.agda) | The jet pairing ⟨f, g⟩ = Λ (f · g) of `Arithmetic.MultiplicityPairing` is a Frobenius form: `⟨⟩-assoc` (⟨f·g, h⟩ ≈ ⟨f, g·h⟩) and `⟨⟩-sym`, both from the polynomial product laws through `Λ-cong`. With the nondegeneracy of `Arithmetic.MultiplicityBoxDuality.box-dual` this shows the jet pairing is not merely a dual pair; the compatible multiplication is the ordinary polynomial product and Λ is its trace functional. Companion: `Matrix.TracePairing` (agda-linear-algebra). |
| agda-linear-algebra [`Freyd.Presentation`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Presentation.agda), [`Freyd.Cokernel`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Cokernel.agda), [`Freyd.Example`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Example.agda) | Finitely presented modules over a semiring as presentation matrices (Posur, *A constructive approach to Freyd categories*, Def. 3.1): maps with a respecting witness, equality modulo relations `≈P` (equivalence, composition congruence, identity and associativity up to `≈P`), cokernel `[ρB ; datum f]` with `cokernel-lift`, `cokernel-factors`, `cokernel-unique`. [`Freyd.RingBridge`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/RingBridge.agda) (rings only): `≈P ⇔ ≈¹` (`datum f = datum g + H·ρB`), `kills`, `cokernel-lift-ring` take the premise `g ∘ f ≈P 0`. [`Freyd.Kernel`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Kernel.agda) (parameter: a weak-kernel operation `WeakKernel`): kernel presentation, `inclusion`, `kernel-zero` (f ∘ inclusion ≈ 0), `Lift.lift` / `Lift.lift-factors` and `Unique.unique` (the kernel universal property) from two weak kernels; [`Freyd.FieldKernel.fieldWeakKernel`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/FieldKernel.agda) instantiates the weak kernel over 𝔽_q from [`LinearAlgebra.KernelBasis`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/KernelBasis.agda) (left kernel = transpose of the right kernel of Mᵀ); [`Freyd.F2`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/F2.agda) gives 𝔽₂ on `Fin 2` and computes the kernel of the sum map 𝔽₂² → 𝔽₂ (one generator, no relations) by `refl`; [`Integer.WeakKernel.integerWeakKernel`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Integer/WeakKernel.agda) instantiates it over ℤ from the Smith certificate U·A·V = D: K is the rows of U at zero rows of D, and x·A = 0 factors through K with coefficients x·U⁻¹ (ℤ has no zero divisors). Theorem 6.3 is not formalized. |
| [`Arithmetic.WireRewrite`](../src/Arithmetic/WireRewrite.agda) | `Rewrite` certificate (`lhs ≈ Σ branches`) and `substitute`: a checked base identity survives contraction with arbitrary client factors. Existence of base identities is not assumed. [`Arithmetic.WireRewriteExamples`](../src/Arithmetic/WireRewriteExamples.agda): over ℕ, a shared selector over two weight-1 branches gives 2 and independent selectors give 4, so connectedness is a precondition of selector grouping. |
| [`Arithmetic.SaturationDefect`](../src/Arithmetic/SaturationDefect.agda) | Diagonal (Smith-exponent) model of the local saturation defect: length additive under composition (`length-additive`); residue and precision-k defects subadditive (`residue-subadditive`, `truncated-subadditive`); `truncated≤length`, `truncated≤k*residue`. The identification with Λ(uS)/uΛ(S) is the cited classical result, not proved. |
| [`Arithmetic.SnakeCounting`](../src/Arithmetic/SnakeCounting.agda), [`Arithmetic.SnakeCountingExample`](../src/Arithmetic/SnakeCountingExample.agda) | Lagrange's theorem for finite cyclic p-groups, as an explicit bijection rather than only an equation on exponents: `layerStep` builds `Fin (p ^ (d + e)) ↔ Fin (p ^ d) × Fin (p ^ e)` from the standard-library quotient–remainder bijection on `Fin` (`Data.Fin.Properties.combine-remQuot`/`remQuot-combine`), transported along `p ^ (d+e) ≡ p ^ d * p ^ e`; `subgroupQuotient` reads it as the subgroup p^k·(ℤ/p^e) (order p^(e∸k)) against the quotient ℤ/p^k (order p^k). `layers↔` iterates the step along a whole chain of exponents (`Data.Vec.Base.Vec ℕ`, via `Function.Properties.Inverse.↔-trans` and `Data.Product.Algebra.×-cong`), giving the counting form of Jordan–Hölder length additivity — total order = product of the successive quotient orders — for the concrete lattice of subgroups of a cyclic p-group. A genuinely combinatorial strengthening of the purely numerical sum identity already proved by `Arithmetic.SaturationDefect.length-additive`; no new arithmetic lemma, only the bijection. Not covered: non-cyclic finite abelian p-groups and the categorical snake lemma itself. |
| [`Arithmetic.ModularCokernel`](../src/Arithmetic/ModularCokernel.agda) | `cokernel` counts output cosets. `Composition.subadditive` bounds their exponent for rectangular matrices. `truncated-subadditive` gives the full-row case. |
| [`Arithmetic.SmithMinor`](../src/Arithmetic/SmithMinor.agda) | `Certificate.minor`, `greatest` and `nonzero` characterize the determinantal divisor at the pivot count and find a nonzero minor. |
| [`Arithmetic.SmithBlock`](../src/Arithmetic/SmithBlock.agda) | Over ℤ: `product-split`; `block-char`: for gₖ = f₀⋯f_{k−1} ≠ 0 and k+r ≤ m,n, q ∣ fₖ⋯f_{k+r−1} ⇔ q·gₖ divides every (k+r)-minor. Composes [`Integer.SmithDivisors.divides`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Integer/SmithDivisors.agda)/`greatest` (agda-linear-algebra). ℤ case of the consecutive-invariant statement behind BKF §1.5.3 Lemma 5; the DVR statement is not proved. |
| [`Arithmetic.SmithProduct`](../src/Arithmetic/SmithProduct.agda) | Over ℤ: `bridge` (compound minor on words = determinant of the selected submatrix); `prefix-mul`: gₖ(A)·gₖ(B) ∣ gₖ(AB) for k ≤ m, l (Cauchy–Binet via [`Matrix.Compound.minor-product`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/Compound.agda)). In valuations: the k smallest invariants of AB sum to at least those of A plus those of B, one family of inequalities in the relative-position triangle (BKF §1.5.4 Lemma 8); the dominance statement is not proved. |
| [`Arithmetic.RationalRank`](../src/Arithmetic/RationalRank.agda) | `smith-rank` and `unique` characterize the pivot count by nonzero minors over ℚ. See Gantmacher, *The Theory of Matrices*, Vol. 1, Chapter I, §3. |
| [`Matrix.IntegerHadamard`](../src/Matrix/IntegerHadamard.agda), [`Arithmetic.SmithHadamard`](../src/Arithmetic/SmithHadamard.agda) | `hadamard-ℤ` bounds the squared determinant. `Comparison.Selected.index-bound` and `prime-bound` apply it to a nonzero minor of pivot size. |
| [`Algebra.AMGM`](../src/Algebra/AMGM.agda), [`Algebra.SelectedSum`](../src/Algebra/SelectedSum.agda), [`Arithmetic.SmithAMGM`](../src/Arithmetic/SmithAMGM.agda) | `amgm`: r^r·∏x ≤ (∑x)^r over ℕ (tangent-line proof; Hardy–Littlewood–Pólya, *Inequalities*, §2.5). `selected-sum`: a sum of nonnegative integers over an injective selection is at most the full sum. `Smith.Selected.index-amgm` and `prime-amgm`: r^r·d² ≤ T^r and r^r·b² ≤ T^r with T the sum of squares of all entries. |
| [`Algebra.LocalMean`](../src/Algebra/LocalMean.agda), [`Arithmetic.AdelicComparison`](../src/Arithmetic/AdelicComparison.agda) | ATG book Theorem 13.3 at integer scale ℓ over a finite list of distinct primes, with denominators cleared and both sides raised to the power 2q: `local-mean` (per-prime AM–GM), `Local.comparison`, `Smith.adelic-comparison`. [`Arithmetic.SmithPivotValuation.Comparison.adelic-comparison`](../src/Arithmetic/SmithPivotValuation.agda) instantiates e_{p,j} = v_p(dⱼ) (`valuation-prod`, `index-prod`), so no extra hypothesis remains. Real λ and logarithms are not formalized. |
| [`LinearAlgebra.RankSum`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankSum.agda), [`LinearAlgebra.RestrictedKronecker`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RestrictedKronecker.agda) (agda-linear-algebra) | `rank-stack`, `rank-add` (subadditivity), `rank-through`, `rank-banks` (rank (B + ∑_{c<v} X_c·Y_c) ≤ rank B + v·k), `restricted-rank` (C(i,l)·D(j,k) on r restricted labels has rank ≤ r²). Together: the rank count m + v·r² of Feng, §14.2 (arXiv:2612.21913v1). The averaging over label subsets and the singular-value error bound are not formalized. |
| [`Algebra.DeletionComplex`](../src/Algebra/DeletionComplex.agda) | Signed deletion complex on subsets of an n-element set with coefficients in an abelian group: `square-zero` (∂∂ = 0, cone recursion on the first element), `∂-add`, `∂-inverse`; `supported`: the boundary of a chain with c(U) ∈ ∩_{i∈U} A_i (subgroups A_i) has the same property. `bottom`, `hit`, `singletons-within`: the image of C⁻¹ → C⁰ is exactly ∑A_i, so H⁰ = X/∑A_i. [`Algebra.ThreeSubspaceHomology`](../src/Algebra/ThreeSubspaceHomology.agda): for three subgroups, `cycle-component`, `component-cycle` and `boundary⇔` give H⁻¹ ≅ D = (A∩(B+C))/((A∩B)+(A∩C)); `Agreement` checks the degree −2 signs against `∂`. |
| [`LinearAlgebra.FrobeniusLeg`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusLeg.agda) (agda-linear-algebra) | For an entrywise map σ: `stable⇔leg-zero` (rank [S;σS] ≤ rank S ⇔ σS factors through S), `leg-bound`, `Closure.closure-stable` (if σ^(f+1) = id, the stack of σ^k S, k ≤ f, is σ-stable). Fixed-coefficient RREF bases and trace-dual descent are not formalized. |
| [`LinearAlgebra.FrobeniusCore`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusCore.agda) (agda-linear-algebra) | For a ring endomorphism σ of 𝔽_q with σ^(f+1) = id: `dot-hom`, `core` (kernel generators of the σ-closure of ker S), `core-stable` (σ maps the core into itself), `core-inside` (core rows lie in the row space of S), `core-maximal` (every σ-stable T inside S factors through the core): the core is the largest σ-stable subspace of S. |
| [`LinearAlgebra.TwistedTrace`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/TwistedTrace.agda) (agda-linear-algebra) | For an additive θ with θ^f = id on an abelian group: `trace-fixed` (w + θw + ⋯ + θ^(f−1)w is θ-fixed, by telescoping, no division by f), `θ-tr`, `tr-end`. The trace-dual reconstruction of y is not formalized. |
| [`LinearAlgebra.FrobeniusDescent`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescent.agda) (agda-linear-algebra) | Given a trace-dual pair (b, c) for a periodic ring endomorphism σ of 𝔽_q (hypothesis `dual`, existence not proved): `fixed` (the twisted traces Tⱼ(y) are σ-fixed) and `reconstruct` (y = ∑ⱼ bⱼ·Tⱼ(y)). |
| [`LinearAlgebra.FrobeniusDescentExact`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FrobeniusDescentExact.agda) (agda-linear-algebra) | Under σ^(f+1) = id and the exact-order condition, `certificate` constructs the trace-dual pair (agda-linear-algebra `OrbitBasis.Periodic.ExactOrder`), so `fixed` and `reconstruct-vector` hold unconditionally. The RREF criterion (σ-stable ⇔ RREF entries σ-fixed) is [`LinearAlgebra.ReducedEchelon.Finite.leg-fixed`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ReducedEchelon/Finite.agda) in agda-linear-algebra. |
| [`LinearAlgebra.FlagTable`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FlagTable.agda) (agda-linear-algebra) | `two-flag`: for flag steps given by kernels, ν[[P;P′];Q] + ν[P;[Q;Q′]] ≤ ν[P;Q] + ν[[P;P′];[Q;Q′]], i.e. the two-flag table w(i,j) is nonnegative; an instance of `submodular`. `marginal`: ∑_{j<J} w(i,j) telescopes to (R(i,0) − R(i+1,0)) − (R(i,J) − R(i+1,J)), subtraction-free. Normalised rational tables are not formalized. |
| [`LinearAlgebra.ThreeFlagCounterexample`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ThreeFlagCounterexample.agda) (agda-linear-algebra) | `refl` regression: for three distinct lines in 𝔽₂² the three-flag inclusion–exclusion cell is 2 − 3 = −1 (`negative-cell`), so three flags have no nonnegative joint table. |
| [`Integer.BaseChangeExample`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Integer/BaseChangeExample.agda) (agda-linear-algebra) | `refl` regression for base change: [[1,0],[1,2]] has Smith form diag(1,2) over ℤ (ℤ(1,0) ∩ ℤ(1,2) = 0) but rank 1 over 𝔽₂ (the reduced lines coincide). |
| [`LinearAlgebra.RowBasis`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RowBasis.agda) (agda-linear-algebra) | Rank factorization over 𝔽_q: `Factorization.factor` (A = F·R with r = rank A, `rank-r`), `right-inverse` (R·S = I), `sandwich` (G·A·S = I); `left-inverse` for nullity-zero matrices. |
| [`LinearAlgebra.KroneckerRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/KroneckerRank.agda) (agda-linear-algebra) | `kronecker-rank`: rank (A ⊗ B) = rank A · rank B over 𝔽_q; `rank-productˡ`: rank (X·Y) ≤ rank Y. |
| [`LinearAlgebra.ConditionalInformation`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ConditionalInformation.agda) (agda-linear-algebra) | `observation-count`: q^(rank B)· | im (A·K_B) | = q^(rank [A;B]), the counting form of H_q(AX \ | BX) = rank [A;B] − rank B for uniform X. |
| [`Algebra.UltrametricPartition`](../src/Algebra/UltrametricPartition.agda) | For an ℕ-valued ultrametric, x ~ₜ y ⇔ d x y < t is an equivalence for t > 0 (`equivalence`) and nested in t (`nested`); closed under `relabel`, `scale` and max-`product`. `from-partitions`: nested decidable equivalences, total at some level, give d x y = least level joining x and y. Rational times are not formalized. |
| [`Algebra.RationalUltrametric`](../src/Algebra/RationalUltrametric.agda) | ℚ-valued ultrametrics (rational merge times): x ~ₜ y ⇔ d x y < t is an equivalence for t > 0 (`equivalence`), nested in t (`nested`). |
| [`Lattice.NormalisedTable`](../src/Lattice/NormalisedTable.agda) | For an ℕ-table with total N > 0, the rational table m/N has nonnegative entries (`nonneg`) summing to 1 (`sums-to-one`); `embed`, `embed-+` give the additive embedding ℕ → ℚ. |
| [`Lattice.Independence`](../src/Lattice/Independence.agda) | Witness val (X ∧ Y) = 0 in a modular ℕ-valued lattice: `additive` (val (X∨Y) = val X + val Y), `relative`, `shrink`, `symmetric`, `additive₃`. |
| [`Lattice.IntersectionDefect`](../src/Lattice/IntersectionDefect.agda) | `defect`: for W ≤ U ∧ V, val U + val V = val (U ∨ V) + val W + rel (U ∧ V) W, the base-change intersection defect as a quotient size. |
| [`Arithmetic.BaseChangeIntrinsic`](../src/Arithmetic/BaseChangeIntrinsic.agda) | `refl` example: 2ℤ ⊆ ℤ modulo 2 has intrinsic dimension 1 (`intrinsic`) but realised image dimension 0 (`realised`). |
| [`Algebra.EulerCharacteristic`](../src/Algebra/EulerCharacteristic.agda) | `euler`: from c_s = h_s + r_s + r_{s+1} with r₀ = r_{n+1} = 0, Σ (−1)^s c_s = Σ (−1)^s h_s (corrected inclusion–exclusion for arrangement complexes). |
| [`Algebra.FourPlaneHomology`](../src/Algebra/FourPlaneHomology.agda) | `refl` matrix presentation: four planes in 𝔽₂³ have homology dimensions (H⁰, H⁻¹, H⁻²) = (0, 0, 1); nonzero homology below degree −1. |
| [`Algebra.DistributiveAcyclic`](../src/Algebra/DistributiveAcyclic.agda) | `acyclic`: under a recursive distributivity witness `Dist X As` (explicit decompositions A₀ ∩ ΣAᵢ = Σ(A₀∩Aᵢ) inside X, inherited by restriction and deletion), every arrangement cycle vanishing at ∅ is a boundary of an arrangement chain; also `∂-clear` (∂ never reads ∅), `∂-singletons`, subgroup intersection `_∩_`. |
| [`Algebra.TopVanishing`](../src/Algebra/TopVanishing.agda) | `top-vanish`: for n ≥ 2 subgroups with ⋂ Aᵢ = 0, every arrangement cycle supported on (n−1)-subsets is 0, so H^{−(n−1)} = 0. Direct argument, no long exact sequence. |
| [`Algebra.MayerVietoris`](../src/Algebra/MayerVietoris.agda), [`Algebra.MayerVietorisExample`](../src/Algebra/MayerVietorisExample.agda) | Mayer–Vietoris for two subgroups, as exactness of the two-element arrangement complex A₁ ∩ A₂ → A₁ ⊕ A₂ → A₁ + A₂ → 0. `cell x` is the chain concentrated at {0,1}; `cell-left`/`cell-right` give its singleton values x⁻¹ and x, `composite-zero` that they multiply to ε, `injective` that a cell with vanishing values is zero, and `middle` that a pair (a₁ ∈ A₁, a₂ ∈ A₂) with a₁ ∙ a₂ ≈ ε comes from a₂ ∈ A₁ ∩ A₂ (it lies in A₁ because a₂ ≈ a₁⁻¹). Degree 0 is already `Algebra.DeletionComplex.bottom`/`hit`/`singletons-within`. Element-level and constructive: no finiteness, no dimension count. The dimension form is `LinearAlgebra.RankSubmodular` in agda-linear-algebra, a different statement about the same sequence. Example: 2ℤ and 3ℤ in ℤ, the pair (6, −6) coming from −6 ∈ 6ℤ. |
| [`Algebra.NestedArrangement`](../src/Algebra/NestedArrangement.agda) | Three subgroups: the arrangement complex is exact in the middle when one contains the other two. `middle` takes a₁ ∈ A₁, a₂ ∈ A₂, a₃ ∈ A₃ with a₁ ∙ (a₂ ∙ a₃) ≈ ε to the chain cell₁₃(a₁⁻¹) ∙ cell₂₃(a₂⁻¹), proves it lies in the arrangement using A₁ ⊆ A₃ and A₂ ⊆ A₃, and computes its three singleton boundaries as a₁, a₂, a₃ (`cell₁₃-values`, `cell₂₃-values`, combined by `∂-add`). Without a containment exactness fails: the three lines ⟨(1,0)⟩, ⟨(0,1)⟩, ⟨(1,1)⟩ in 𝔽₂² give dim H⁻¹ = 1 (`checks/check_arrangement_exactness.py`). |
| [`Algebra.ChainArrangement`](../src/Algebra/ChainArrangement.agda), [`Algebra.ChainArrangementExample`](../src/Algebra/ChainArrangementExample.agda) | Mayer–Vietoris for a chain of subgroups: `solve` shows every degree −1 cycle of a monotone arrangement A₀ ⊆ ⋯ ⊆ A_{n−1} bounds. Given aᵢ ∈ Aᵢ with `prod a ≈ ε`, it returns a chain in the arrangement whose boundary at the singleton {i} is aᵢ. The proof recurses by merging the first two entries (legitimate since a₀ ∙ a₁ ∈ A₁), so the bounding chain sits on the adjacent pairs with the inverse partial products as values and no sign bookkeeping for a general pair is needed. Monotonicity is transport along toℕ i ≤ toℕ j. Helpers `atNone`, `atNone-none`, `atNone-true`, `atNone-cases`. Generalizes `Algebra.MayerVietoris` and `Algebra.NestedArrangement`; the monotonicity hypothesis is necessary by `checks/check_arrangement_exactness.py`. Example: 4ℤ ⊆ 2ℤ ⊆ ℤ with the cycle (4, 2, −6), bounding cell value −4 by `refl`. |
| [`Algebra.ConeTransfer`](../src/Algebra/ConeTransfer.agda) | With the deletion arrangement acyclic (`Acyclic`, all degrees): `lift` (restriction cycles extend to full cycles), `to-full`/`to-res` (a full cycle is a boundary iff its A₀-part is a restriction boundary); constructive form of H(full) ≅ H(restriction)[1] from the cone long exact sequence. Without any acyclicity: `true-cycle` (the true part of a full cycle is a restriction cycle: the connecting map is defined on cycles), `false-bounds` (that part is minus the boundary of the false part, so it dies in the deletion arrangement), and `lift-bounded` (a restriction cycle that bounds in the deletion arrangement is the true part of a full cycle), `inj`/`inj-in`/`∂-inj`/`from-del` (the deletion part injects with vanishing true part, compatibly with ∂, so deletion cycles give full cycles) and `exact-at-full` (a full cycle whose true part bounds in the restriction is a boundary times the injection of a deletion cycle). These are the exactness witnesses of the mapping cone; the two acyclic results are now instances: `lift` = `lift-bounded` with acyclicity supplying the bounding chain, and `to-full` = `exact-at-full` with acyclicity killing the leftover deletion cycle. `exact-at-del` closes the third spot: a deletion cycle whose injection bounds in the full complex differs from a restriction cycle by a deletion boundary. |
| [`Algebra.FullAcyclic`](../src/Algebra/FullAcyclic.agda) | `full-acyclic`: `Dist X As` and `Spanning` (X = Σ Aᵢ with witnesses) give `ConeTransfer.Acyclic` (every cycle, degree 0 included, is a boundary). |
| [`Algebra.ProjectiveDist`](../src/Algebra/ProjectiveDist.agda) | `proj-dist`: a compatible family of additive projections Pᵢ onto Aᵢ (each preserving X and all Aⱼ) gives `Dist X As`; covers coordinate arrangements over any ring. |
| [`Algebra.CoordinateHyperplanes`](../src/Algebra/CoordinateHyperplanes.agda) | Over any commutative ring, d ≥ 2: `proj` (zeroing a coordinate), `spanning` (v = P₀v + v₀e₀), `coordinate-acyclic`: the coordinate hyperplane arrangement in Rᵈ is acyclic in all degrees. |
| [`Algebra.ArrangementTransport`](../src/Algebra/ArrangementTransport.agda) | `∂-hom`: an additive map commutes with ∂; `cycle→`, `boundary→`: cycles and boundary equations transport along it. |
| [`Algebra.HomologyIs`](../src/Algebra/HomologyIs.agda) | `HomologyIs X As Z 0`: a class map λ with cycle boundary ⇔ λ = 0 and λ onto Z. `step`: acyclic deletion + restriction homology Z ⇒ full homology Z. `zero-base`: all Aᵢ = 0 ⇒ homology X via the value at ∅. |
| [`Algebra.HomologyTransport`](../src/Algebra/HomologyTransport.agda) | `transport`: additive φ, ψ, inverse on X and matching the subgroups, carry `HomologyIs` from (X′; A′) to (X; A) via f ↦ λ′(ψ ∘ f). |
| [`Algebra.HeightTower`](../src/Algebra/HeightTower.agda) | `tower`: over any commutative ring, B = {Σv = 0} and the coordinate hyperplanes in Rⁿ (n ≥ 1) have arrangement homology R¹ (class map onto R¹; degree not tracked). Induction: `zero-base`, then `step` with `coordinate-acyclic` and `transport` along y ↦ (−Σy, y). |
| [`Algebra.HeightTowerDegree`](../src/Algebra/HeightTowerDegree.agda) | `local`: the tower class map reads only values on sets of size m (ambient R^{m+1}); `off-degree`: cycles vanishing on all size-m sets are boundaries. With `HeightTower.tower`: homology R in degree m = n − 1 (report Thm 4.3). |
| [`Algebra.GradedVanishing`](../src/Algebra/GradedVanishing.agda) | `Acyc≥` (homology vanishes in degrees ≥ L), `∂-agree` (∂ is homogeneous), `mono≥`, `zero≥`, `top≥`, `cone≥` (graded cone transfer); `vanishing`: given a `Length` (len Y = 0 ⇒ Y = 0; Y ⊆ A or len(Y∩A) < len Y), homology vanishes in degrees ≥ max(1, len X) (report Thm 4.2). |
| [`Algebra.CodedVanishing`](../src/Algebra/CodedVanishing.agda) | `Coded` (codes with ⟦_⟧, meet, length, zero and split laws), `Acyc≥-resp`; `vanishing`: homology vanishes in degrees ≥ max(1, len X) for coded arrangements. |
| [`Algebra.SubspaceVanishing`](../src/Algebra/SubspaceVanishing.agda) | Over 𝔽_q, subspaces ker R ([`Presentation.Subspace`](../src/Presentation/Subspace.agda)): `⟦_⟧`, `coded` (meet = stacked constraints, len = dim; split from decidable inclusion and `strict`); `vanishing`: report Thm 4.2 with dim. |
| [`Presentation.DeletionMatrix`](../src/Presentation/DeletionMatrix.agda) | Block-recursive incidence matrix D_{m+1} = [[D_m, I],[0, −D_m]] on subsets, `sumV`, `apply`; `apply-∂`: D·c = ∂c (`DeletionComplex`); `apply-apply`: D² = 0. Any commutative ring.; `DD` (D² = 0 entrywise), `δ-sup`, `D-sup` (support). |
| [`Presentation.SubsetIndex`](../src/Presentation/SubsetIndex.agda) | Subsets ↔ Fin 2^m (`enc`, `dec`, `dec-enc`, `enc-dec`); `Sums.sum-split`, `Sums.sum-dec`. |
| [`Presentation.DeletionMatrixFin`](../src/Presentation/DeletionMatrixFin.agda) | `Dfin` (deletion matrix over Fin 2^m), `Dfin-square`. |
| [`Presentation.ArrangementComplex`](../src/Presentation/ArrangementComplex.agda) | Flattened chains R^{2^m·n}: `δ` (Dᵀ ⊗ I), `δ-chain` (δ computes ∂), `δ-square`, `sum-combine`. |
| [`Presentation.ArrangementConstraints`](../src/Presentation/ArrangementConstraints.agda) | Constraint matrix `Q` for Aᵢ = ker Rᵢ, `Q-at`, `δ-preserves` (∂ keeps arrangement chains). |
| [`Presentation.ArrangementFreyd`](../src/Presentation/ArrangementFreyd.agda) | Q5: chain module `C` (Freyd kernel of Q), boundary `d` (lift of δ), `d²`, cycles and homology `H` via [`Freyd.Homology.CyclesAndBoundaries`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Homology.agda), for any `WeakKernel` (fields, ℤ). |
| [`Algebra.QuotientGroup`](../src/Algebra/QuotientGroup.agda) | `_/_`: G/D as the same carrier with x ≈ y ⇔ x∙y⁻¹ ∈ D; `lift`; `sub/` (subgroups ⊇ D descend). |
| [`Algebra.Normalize`](../src/Algebra/Normalize.agda) | `inside-dist` (X ⊆ all Aᵢ ⇒ Dist), `D-acyclic`; `normalize`: for D ⊆ X, Aᵢ, homology Z of (X/D; Aᵢ/D) gives homology Z of (X; A) with the same class map (Lemma 1.4, quotient-to-original direction). |
| [`Algebra.NormalizeConverse`](../src/Algebra/NormalizeConverse.agda) | `HomologyOnCycles` (class map on cycles). `descend`: for D ⊆ X, Aᵢ and an additive class map of (X; A) onto an abelian group Z, the quotient (X/D; A/D) has homology Z via λ(f − g), g a D-valued correction (Lemma 1.4, original-to-quotient direction). |
| [`Algebra.TopMemberContraction`](../src/Algebra/TopMemberContraction.agda) | For X ⊆ A₀: `h` ((hf)(0∪V) = f(V), 0 elsewhere) with `homotopy` (∂h + h∂ = id), `h²` (h² = 0), `h-in`; sign-free, any coefficients (report Cor 2.3). |
| [`Algebra.BooleanContraction`](../src/Algebra/BooleanContraction.agda) | `hS S`: insert the least index of S; `homotopy`: for nonempty S and chains supported on subsets of S, ∂hS + hS∂ = id (no signs). One-coordinate case of report Thm 3.6. |
| [`Algebra.CoordinateContraction`](../src/Algebra/CoordinateContraction.agda) | Coordinate arrangements in Kᵈ (K any abelian group; S j i ⇔ eⱼ ∈ Aᵢ, every eⱼ in some Aᵢ): `h` (coordinatewise `hS`), `homotopy`: ∂h + h∂ = id on arrangement chains. Report Thm 3.6, sign-free. |
| [`Algebra.LinearCRT`](../src/Algebra/LinearCRT.agda) | `glue`: pairwise compatible v₀,…,v_n (vᵢ − vⱼ ∈ Aᵢ + Aⱼ with decompositions) glue to w with w − vᵢ ∈ Aᵢ, under `DualDist` (⋂ᵢ(Aᵢ + A₀) = (⋂ᵢAᵢ) + A₀ with witnesses, recursively). |
| [`Algebra.ComaximalCRT`](../src/Algebra/ComaximalCRT.agda) | `dual-dist`: pairwise comaximal ideals (explicit 1 = a + b) satisfy `LinearCRT.DualDist`; `crt`: compatible residues glue (classical CRT as an instance of `LinearCRT.glue`). |
| [`Arithmetic.WittCarry`](../src/Arithmetic/WittCarry.agda) | For c with p·c(x,y) = x^p + y^p − (x+y)^p over ℤ (p ≥ 1): `carry-cocycle`, `carry-symmetric`, `carry-unit` (p·c is the coboundary of x ↦ x^p; cancel p). |
| [`Arithmetic.IntegerModRing`](../src/Arithmetic/IntegerModRing.agda) | `ℤmod m`: ℤ with x ≈ y ⇔ m ∣ x − y as a commutative ring; `lift` (≡ ⇒ ≈). |
| [`Arithmetic.WittCarryPrime`](../src/Arithmetic/WittCarryPrime.agda) | For prime p: `carry` with p·carry(x,y) = x^p + y^p − (x+y)^p (from `Algebra.Frobenius.frobenius-+` in ℤ/p); `cocycle`, `symmetric`, `unit`. |
| [`Arithmetic.WidthBuckets`](../src/Arithmetic/WidthBuckets.agda) | `buckets`: Σ_s F s = Σ_v Σ_s [key s = v]·F s for any bucket map on branch sequences (each sequence in exactly one width bucket); `svec-sum` exchanges sequence and bucket sums. |
| [`Arithmetic.LevelCount`](../src/Arithmetic/LevelCount.agda) | `count-binomial`: the first-coordinate recursion for exponent tuples of level ≤ d gives C(m + d, m) (count part of Camps Moreno et al., Lemma 5.3; graded-lex prefix not formalized). |
| [`Reduction.Univariate`](../src/Reduction/Univariate.agda) | Canonical remainder modulo a monic H (lower coefficients h) over any commutative ring: `witness` (q·H + F̄ = F), `unique`, `idempotent`, `additive`, `homogeneous`; deg F̄ < deg H by type. |
| [`Reduction.MonicSemantics`](../src/Reduction/MonicSemantics.agda) | `compose-sem`: `Polynomial.Monic.compose h q r` = q·H + r in `Polynomial.ListRing` (H = `monic h`). |
| [`Reduction.UnivariateIdeal`](../src/Reduction/UnivariateIdeal.agda) | `ideal`: F = Q·H + F̄ in R[X] with explicit Q; `bounded`: F̄ has deg H coefficients. |
| [`Reduction.MonicPower`](../src/Reduction/MonicPower.agda) | `Monic-mul` (degrees add), `Monic-pow` (G^r monic of degree r·d), `lower`/`lower-monic` (a monic P of degree D is `monic (lower D P)`), so G^r is a divisor for [`Reduction.UnivariateIdeal`](../src/Reduction/UnivariateIdeal.agda). |
| [`Reduction.PowerRemainder`](../src/Reduction/PowerRemainder.agda) | For G monic of degree d: `power-ideal` (F = Q·G^r + F̄) and `power-bounded` (F̄ has r·d coefficients). |
| [`Reduction.Multivariate`](../src/Reduction/Multivariate.agda) | In `Polynomial.Multivariate` (n variables), for G ∈ R[X] monic of degree d and any variable xᵢ: `idealAt` (F = Qᵢ·G(xᵢ)^r + F̄, explicit Qᵢ), `boundAt` (deg_{xᵢ} F̄ < r·d); `pow-embed` (embedding coefficients commutes with powers), `Monic-lift`. |
| [`Reduction.MonicCancel`](../src/Reduction/MonicCancel.agda) | `cancel`: if H is monic of degree p and deg(D·H) < p then D = 0 (any commutative ring). Hence `remainder-unique` and `quotient-unique`: two decompositions F = Q·H + R with deg R < p agree. |
| [`Reduction.RemainderLaws`](../src/Reduction/RemainderLaws.agda) | From `remainder-unique`: the remainder mod G^r respects ≈ₚ (`remainder-cong`), is R-linear (`remainder-+`, `remainder-·`), fixes polynomials of degree < r·d (`remainder-idem`) and is idempotent (`remainder-twice`).; `remainder-kill` (multiples of G^r reduce to 0). |
| [`Reduction.AllVariables`](../src/Reduction/AllVariables.agda) | For divisors Gᵢ^rᵢ (Gᵢ monic of degree dᵢ, one per variable): `reduceAll` (reduce in x₀, then each coefficient recursively), `boundAll` (deg_{xᵢ} < rᵢ·dᵢ for every i), `idealAll` (F = Σᵢ Qᵢ·Gᵢ(xᵢ)^rᵢ + F̄ with explicit `quotients`). |
| [`Reduction.AllVariablesLaws`](../src/Reduction/AllVariablesLaws.agda) | `reduceAll-cong`, `reduceAll-+`, `reduceAll-0`; `reduceAll-kill`/`reduceAll-combo` (I reduces to 0); `reduceAll-idem` (bounded F fixed); `reduceAll-unique`: F = Σ Qᵢ·Gᵢ(xᵢ)^rᵢ + F′ with F′ bounded in every variable ⇒ F′ = reduceAll F. `reduceAll-reduceAt`: reduceAll ∘ reduceAt i = reduceAll. Quotients are not unique for n ≥ 2. |
| [`Reduction.Commute`](../src/Reduction/Commute.agda) | `linear`: reduction in one variable is additive and commutes with constants of R; `outer-commute`: such a map on coefficients commutes with the outer remainder (by uniqueness); `commute`: for i ≠ j, reducing mod G(xᵢ)^r and mod G′(xⱼ)^r′ in either order agrees. |
| [`Reduction.TotalDegree`](../src/Reduction/TotalDegree.agda) | `TotLt n K F` (all monomials of total degree ≥ K vanish). `base-change`: the remainder commutes with R → R[x₁,…]; `reduceAt-tot`, `reduceAll-tot`: reduction keeps TotLt K (rem(a·x₀^s) = a·e(rem X^s) and deg rem X^s ≤ s). |
| [`Reduction.Basis`](../src/Reduction/Basis.agda) | Bounded monomials are a basis of R[x]/I: `spanning` (F ≡ reduceAll F, bounded), `independent` (bounded ∩ I = 0), `bounded-unique` (bounded and congruent ⇒ equal). |
| [`Reduction.GridJets`](../src/Reduction/GridJets.agda) | G = Π_{a∈S}(X−a): `Bprod-monic`; `multiple-jet` (jets of order < r of Q·G^r vanish at nodes); `jet-preserved`: the remainder mod G^r has the same Hasse jets of order < r at every node (univariate; reuses `mrb-jet-below`, `low-prod`). |
| [`Reduction.GridJetsAll`](../src/Reduction/GridJetsAll.agda) | `Jet p ks F` (multivariate Hasse jet), `Jet-+`, `Jet-cong`, `Jet-0`; `jet-kill` (Q·Gᵢ(xᵢ)^rᵢ has zero jets when pᵢ ∈ Sᵢ, kᵢ < rᵢ); `jet-reduceAll`: Jet p ks (reduceAll F) = Jet p ks F for every admissible (p, ks). |
| [`Reduction.Footprint`](../src/Reduction/Footprint.agda) | `footprint`: for grid divisors and F of total degree < K, F̄ = reduceAll F is bounded in every variable, has total degree < K, F − F̄ ∈ I with explicit quotients, and F̄ has the same admissible Hasse jets on the grid. |
| [`QEC.CSSCleaning`](../src/QEC/CSSCleaning.agda) | For a CSS code over 𝔽_q with erased block E: `cleaning` (ℓ_X(E) + ℓ_Z(Ē) + rank H_X + rank H_Z = n, i.e. ℓ_X(E) + ℓ_Z(Ē) = k), `erasure-criterion` (no X-logical on E ⇔ all k Z-logicals supported on Ē); `reindex-rank` (column reindexing preserves rank). |
| [`ZK.PerfectHiding`](../src/ZK/PerfectHiding.agda) | `perfect-hiding`: for uniform X, AX leaks nothing beyond BX ( | im (A·K_B) | = 1) ⇔ rank [A;B] = rank B. |
| [`Matrix.MinorSelection`](../src/Matrix/MinorSelection.agda) | `rows` and `columns` prove injectivity of selections with nonzero determinant over a commutative ring. |
| [`Arithmetic.PrimeBudget`](../src/Arithmetic/PrimeBudget.agda), [`Arithmetic.SmithPrimeBudget`](../src/Arithmetic/SmithPrimeBudget.agda) | `combine` joins distinct prime powers. `For.minor-bound` bounds their product by a nonzero minor. |
| [`Arithmetic.SmithDefect`](../src/Arithmetic/SmithDefect.agda) | `loss-balance` relates the truncated defect to the modular image exponent. `At.fibre-by-defect` separates this defect from the free columns. `loss-at-one` and `stable` recover the residue and full length formulas. |
| [`Arithmetic.Saturation`](../src/Arithmetic/Saturation.agda) | `saturate` constructs A = JF with PJ = I. `Split.include` and `Split.recover` identify the image of J with the saturation. |
| [`Arithmetic.MatrixIndex`](../src/Arithmetic/MatrixIndex.agda), [`Arithmetic.SaturationIndex`](../src/Arithmetic/SaturationIndex.agda) | `smith-order` enumerates the saturation quotient. `index-invariant` proves independence of the basis. `SmithDefect.LocalIndex.stable-index` gives the valuation of its order. |
| [`Arithmetic.MatrixCorrection`](../src/Arithmetic/MatrixCorrection.agda), [`Arithmetic.MatrixCorrectionExample`](../src/Arithmetic/MatrixCorrectionExample.agda) | `Compute.smith-law` and `Compute.Local.length-law` give the [kernel correction from two matrices](ATG-TEXTBOOK.md#computing-the-saturation-from-a-matrix). `ratio-correct` equates the index ratio with the enumerated kernel order. |
| [`Arithmetic.TriangleSupport`](../src/Arithmetic/TriangleSupport.agda), [`Arithmetic.TriangleSupportExample`](../src/Arithmetic/TriangleSupportExample.agda) | Corner tests on labels i, j, k ∈ ℕ, as equations: j = i + a, k = j + b, k = i + 2c with a, b, c ∈ B (`Survives`). For progression-free B (a + b = 2c ⇒ a = b = c): `steps-agree` (a = b = c), `survives⇔progression` (the survivors are exactly (i, i + u, i + 2u) with u ∈ B; the backward direction `progression⇒survives`, and `survivor` for each start and step, hold for every B), and `survivor-first`, `survivor-second`, `survivor-outer` (each of the pairs (i, j), (j, k), (i, k) determines the triple). These are the finite claims of the three-wire restriction ending [§5.1 of Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25). The example takes start 1, step 2 in B = {1, 2}; in B = {1, 2, 3} the steps 1, 3 and half gap 2 pass on (1, 2, 5), which is not a progression, and every pair has two survivors. Not formalized: the count ⌊n/3⌋·|B| of survivors, Behrend's progression-free sets and the half-perimeter price bound. |
| [`Arithmetic.ConnectedSelector`](../src/Arithmetic/ConnectedSelector.agda) | On a graph whose vertices are all reachable from a reference vertex, an edge-consistent selector assignment is constant (`along`, `constant`, `recover`). First step of the width-bucket selector argument (euclidean-tensor-geometry followup §1.1); the counting bijection between consistent assignments and branch sequences is not formalized. |
| [`Arithmetic.PayloadSplit`](../src/Arithmetic/PayloadSplit.agda) | `Vec B (w₁+…+w_k) ≃ Vec B w₁ × … × Vec B w_k` by `join`/`split` (`split-join`, `join-split`): the dependent concatenation/splitting step of the width-bucket argument (followup §1.1). |
| [`Arithmetic.SelectorCount`](../src/Arithmetic/SelectorCount.agda) | Over a commutative semiring, for n+1 vertices and branch set Fin a: Σ over assignments of [constant]·F equals Σ_x F(x,…,x) (`count`); only constant assignments survive (`single`). Finite-sum reindexing behind the accepted-selector count of the width-bucket argument (followup §1.1); width buckets and payload splitting are not formalized. |
| [`Arithmetic.EqualitySelector`](../src/Arithmetic/EqualitySelector.agda) | Coefficient extraction at unit-separated nodes (`extraction` from `VandermondeInverse.NV`), `filter-powers`, `selected`, `none`, the degree gap (`gap-above`, `gap-below`) and the quadratic equality selector (`quadratic-match`, `quadratic-mismatch`): at every exponent i ≤ 2MD + M² the extracted coefficient is q_D·[i = 2MD + M²] if τ = h and 0 otherwise. Ring-level counterpart of Alpöge, `Notes/EqualitySelector/QuadraticFilter.lean`. |
| [`Arithmetic.HankelAntiTriangular`](../src/Arithmetic/HankelAntiTriangular.agda); agda-linear-algebra [`LinearAlgebra.LevelTriangularPower`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/LevelTriangularPower.agda), [`LinearAlgebra.PowerFootprint`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/PowerFootprint.agda), [`LinearAlgebra.TensorPairing`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/TensorPairing.agda), [`LinearAlgebra.TensorDuality`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/TensorDuality.agda), [`LinearAlgebra.PairingData`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/PairingData.agda), [`LinearAlgebra.DataDuality`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/DataDuality.agda) | Supporting layers of the box duality: reversed Hankel matrix K = H·R unit lower-triangular with right inverse (`K-diagonal`, `KG`); Kronecker powers of level-triangular matrices (`power-injective-below`); `TensorDuality.power-dual` (n copies of one variable) and `DataDuality.data-dual` and `data-dual⁻¹` (heterogeneous products `⨂` of `PairingData.Data`, one grid and multiplicity per variable; the converse uses the field `Hvan`). |
| [`Arithmetic.MultiplicityBoxDuality`](../src/Arithmetic/MultiplicityBoxDuality.agda) | Theorem 5.6 of Camps Moreno et al., box jets, n variables, one node set per variable, over a commutative ring with unit-separated nodes: `box-orthogonality` (⊆) and `box-dual` (⊇, constructive: a functional on jets vanishing on all monomials of total degree < k is M^{⊗n}·jet(u) with u supported on total degree ≤ n·m − k, m = s·r − 1). `classical-dual` / `classical-dual⁻¹`: Theorem 5.10 in array form (a functional vanishing off a coordinate set P, the zero extension of Lemma 5.8, is in the dual of the projected code iff it annihilates the monomials of level < k iff it equals M^{⊗n}·J^{⊗n}·u with u of level ≤ n·m − k); this avoids the graded-lex ordering and the matrix N_a of the paper's presentation. The converse is proved by solving, via [`LinearAlgebra.TensorDuality.power-dual`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/TensorDuality.agda) and the unit lower-triangular reversed Hankel matrix of [`Arithmetic.HankelAntiTriangular`](../src/Arithmetic/HankelAntiTriangular.agda), not by a dimension count. |
| [`Arithmetic.MultiplicityFootprint`](../src/Arithmetic/MultiplicityFootprint.agda) | Footprint injectivity (`footprint-injective`): over any commutative ring, a bivariate polynomial of total degree < k ≤ s·N whose Hasse jets of total order < N vanish at all pairs of s unit-separated nodes (multiplicity r) is zero. Proof: expand monomials in the monic basis `G^u X^v` (`Polynomial.MonomialExpansion`), reduce to `MixedRadixJets.bivariate-injective-below`, return by `Polynomial.BoundedSum.bipush`. Exact rank for any k, N (two variables): `jets-footprint` (jets are a combination of the footprint columns), `footprint-column` (each footprint column is the jet vector of a polynomial of degree < k), `footprint-independent` (the columns are independent); so the image is free on the footprint { deg κ₁ + deg κ₂ < k, level κ₁ + level κ₂ < N }. Any number k of variables: `footprint-injective-power` (total degree < K ≤ s·N and vanishing jets of total order < N force v = 0), from the matrix lemma [`LinearAlgebra.PowerFootprint.power-footprint-injective`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/PowerFootprint.agda) applied to the factorisation J = Φ·U of monomial jets through basis jets (`J-factors`, `Ui-U`). Exact rank for k variables and any K, N: `FootprintRank.spanning`, `realisation`, `independence`, an application of [`LinearAlgebra.PowerFootprintRank.Rank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/PowerFootprintRank.agda) (uses `U-Ui` from `LinearAlgebra.SquareInverse.left⇒right` and `Ui-triangular`); the image of arrays with total degree < K is free on { κ : total degree < K, total level < N }. Arrays have per-variable exponent < D = r·s; polynomials of larger per-variable degree need reduction mod G^r first (not formalized). |
| [`Arithmetic.MultiplicityCodeInjectivity`](../src/Arithmetic/MultiplicityCodeInjectivity.agda) | Example 5.1 of Camps Moreno et al. over F₂ from the general theorem: for k ≤ 4 the code map on polynomials of degree < k is injective, so the dimension is the monomial count 0, 1, 3, 6, 10 (`injective-below-4`, `counts`). For k = 5, twelve explicit Hermite indicators of degree < 5 (tables from Gauss elimination, checked by evaluation: `hermite-indicator`) give dimension 12. |
| [`Arithmetic.MultiplicityOrthogonality`](../src/Arithmetic/MultiplicityOrthogonality.agda), [`Arithmetic.HermiteTop`](../src/Arithmetic/HermiteTop.agda) | Theorem 5.6 of Camps Moreno et al., orthogonality half, one variable: for deg f < k and deg g < D − k, the jets of f are orthogonal to the Leibniz pairing Σ λ_a(n) Σ_{i≤n} jet^i f · jet^{n−i} g (`orthogonal`, `duality-orthogonal`). The weights λ are the top row of the Hermite inverse N (`top-functional`; ≡-rings). Converse (`HermiteTop.dual-representation`, from `Polynomial.DualFunctional.dual-representation` and `Polynomial.AntiTriangularSolve`): a vector orthogonal to all jets of degree < k is the top-coefficient pairing with some g of degree < d − k, so the one-variable dual is exactly that family. The m-variable case and Theorems 5.10, 5.13 are not proved. |
| [`Arithmetic.MultilinearVandermonde`](../src/Arithmetic/MultilinearVandermonde.agda) | `V≋Z`, `N≋M`: the multilinear matrices `Z = [[1,0],[1,1]]`, `M = [[1,0],[−1,1]]` are the Vandermonde matrix and its interpolation inverse at the nodes {0, 1}; the multilinear transforms are the two-node, multiplicity-one case of `grid-iso`. |
| [`LinearAlgebra.RankStrict`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankStrict.agda) (agda-linear-algebra): `#-strict`, `nullity-strict` (ker G ⊆ ker S with a witness in ker S ∖ ker G ⇒ nullity G < nullity S), `factors-or-drop` (rows of G are combinations of rows of S, or intersecting kernels strictly lowers nullity) | finite field 𝔽_q | constructive counting argument; strict companion of `RankMono.nullity-mono`; classical counterpart: rank [A;B] = rank B iff rowspace A ⊆ rowspace B |
| [`LinearAlgebra.RankSubspace`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankSubspace.agda) (agda-linear-algebra): `stackM`, `stack-kernel`, `factors⇒rank`, `rank⇒factors` (rows of G are combinations of rows of S ⇔ rank [S;G] ≤ rank S) | finite field 𝔽_q | constructive; Q1 base case |
| [`LinearAlgebra.RankSubmodular`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankSubmodular.agda) (agda-linear-algebra): `restrict` (nullity [X;B] = nullity (X·K_B)), `submodular` (nullity [A;B] + nullity [C;B] ≤ nullity [[A;C];B] + nullity B) | finite field 𝔽_q | constructive; classical counterpart: dim(U+W) + dim(U∩W) = dim U + dim W (Axler, *Linear Algebra Done Right*, Thm 2.43) |
| [`LinearAlgebra.RankRelative`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankRelative.agda) (agda-linear-algebra): `rel-zero` (rank [B;A] ≤ rank B ⇔ A factors through B), `rel-triangle` (rank [C;A] + rank B ≤ rank [B;A] + rank [C;B]) | finite field 𝔽_q | relative dimension rel(A,B) = dim(A+B) − dim B, stated additively |
| [`LinearAlgebra.RankPreimage`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankPreimage.agda) (agda-linear-algebra): `rank-cong`, `rel-kernel` (rank [X;B] = rank B + rank (X·K_B)), `rel-image` (rel(A·M, B) = rank (A·(M·K_B))) | finite field 𝔽_q | preimage law rel(f(A),B) = rel(A,f⁻¹B) with f⁻¹B given by kernel generators M·K_B |
| [`LinearAlgebra.ThreeLinesF2`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ThreeLinesF2.agda), [`Freyd.IntegerExample`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/IntegerExample.agda) (agda-linear-algebra) | 𝔽₂, ℤ | `refl` regressions: ranks of three lines in 𝔽₂²; kernel of times2 : ℤ/6 → ℤ/4 is ℤ/3 |

### Row intersections and linear observations

| Dependency module | Result |
|---|---|
| [`Freyd.RowIntersection`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/RowIntersection.agda) | `Pullback.preimage` generates the inverse image of the span of B under multiplication by A. `Pullback.intersection` generates the intersection of the spans of A and B. `factor` returns the shared coefficients of a matching pair. The construction uses a weak-kernel operation over a commutative ring. |
| [`Freyd.SecondIsomorphism`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/SecondIsomorphism.agda), [`Freyd.IntegerExample`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/IntegerExample.agda) | `Quotients.forward` and `backward` prove A/(A∩B) ≅ (A+B)/B over a commutative ring with a weak-kernel operation. Their composites equal the identities modulo presentation relations. The example uses A = 2ℤ and B = 3ℤ. |
| [`Freyd.RowIntersectionF2`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/RowIntersectionF2.agda) | Distinct lines have zero intersection generators. A line intersected with itself yields its original generator. Both computations are checked by `refl`. |
| [`LinearAlgebra.Factorization`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/Factorization.agda), [`LinearAlgebra.RankSubspace`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankSubspace.agda) | `factors⇒determines`, `determines⇒kernel` and `factor` relate functional dependence, kernel inclusion and matrix factorization. Over finite fields, `rank-equality⇔factors` gives the equivalent test that stacking the determined observation preserves rank. [Harremoës, *Entropy Inequalities for Lattices*](https://doi.org/10.3390/e20100784). |
| [`LinearAlgebra.Grassmann`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/Grassmann.agda), [`LinearAlgebra.ThreeLinesF2`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ThreeLinesF2.agda) | `grassmann` proves that the ranks of the sum and intersection add to the sum of input ranks, including for redundant generators. For three distinct lines over 𝔽₂, all pairwise intersections have rank zero and `A ∩ (B + C)` has rank one. |
| [`LinearAlgebra.ConditionalInformation`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ConditionalInformation.agda), [`LinearAlgebra.ConditionalInformationF2`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ConditionalInformationF2.agda) | `conditional-rank` identifies the conditional information with the dimension of `(A+C)∩(B+C)` relative to `C`. The two zero criteria are rank additivity and equality of the intersection with the span of `C`. Three calculations over 𝔽₂ check distinct coordinates, a repeated coordinate, and conditioning on that coordinate. |
| [`LinearAlgebra.ConditionalGluing`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ConditionalGluing.agda), [`LinearAlgebra.ConditionalIndependence`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ConditionalIndependence.agda) | `zero-information⇔gluing` gives a joint input for attainable marginal observations in a common conditioning fibre exactly when conditional information is zero. `zero-information⇔conditional-independence` proves the equivalent cross-multiplied count identity for uniform input using affine fibre sizes. |
| [`LinearAlgebra.BivariantRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/BivariantRank.agda), [`LinearAlgebra.BivariantRankF2`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/BivariantRankF2.agda) | `rank-equation` computes relative rank over a finite field. `generator-invariance`, `relation-invariance`, `source-iso-invariance` and `target-iso-invariance` give presentation invariance. `quotient-chain` proves the nested quotient rule. `composition-rank` splits rank along the induced map of cokernels, and `induced-commutes` proves its quotient square. [Li, Theorem 3.4 and Corollary 6.4](https://arxiv.org/abs/1901.07158). |
| [`LinearAlgebra.ThreeSubspaceDefect`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/ThreeSubspaceDefect.agda) | `defectPresentation` presents the quotient of A∩(B+C) by (A∩B)+(A∩C). `defect-presentation-dimension` computes its dimension, and `corrected-inclusion-exclusion` accounts for the defect in the dimension of A+B+C. The `ThreeLinesF2` example gives defect dimension one. |
| [`Freyd.Homology`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Freyd/Homology.agda) | `CyclesAndBoundaries` lifts an incoming map through the kernel of an outgoing map when their composite vanishes modulo relations. The cokernel of that lift presents cycles modulo boundaries. |
| [`LinearAlgebra.LogicalSupport`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/LogicalSupport.agda), `Coding.Vector.Rank.LogicalSupport` (agda-qec) | `logical-dimension` measures supported cycles modulo supported boundaries. `support-rank-law` computes that dimension from the ranks of the restricted check, the full boundary matrix, and its outside projection. `positive⇒logical` returns a cycle and a functional separating it from all boundaries. The CSS adapter covers the X sector. [PCMI lecture notes, logical dimension on a region](https://www.ias.edu/sites/default/files/Lecture%201%20Quantum%20Singleton%20bound%20and%20Bravyi-Poulin-Terhal%20bound.pdf). |

## Assumptions and scope

- Integer results hold for every base `p ≥ 2` except `SmithValuation`, which needs `p` prime. They are not theorems about general discrete valuation rings.
- `SmithBudget` bounds the `p`-part of `det A`; it does not give `det A ∣ p^(Σδⱼ)`.
- Not proved: a concrete polynomial instance of the graded determinant bound (the statement is generic), unique-minimum equality and cancellation criteria, and the determinant identity for symmetric powers over arbitrary commutative rings (proved over ℤ). Filtration opposition (`Lattice.Opposition`) and signed duality (`Presentation.SignedDuality`) are proved; see the textbook.

## Sources

On the migration branches `Integer.Smith`, `Matrix.Determinant` and `Counting`/`Matrix` come from agda-linear-algebra and agda-probability, `NumberTheory.Valuation` from agda-number-theory, and `Polynomial.ListRing`, `ListTaylor`, `ListTruncated` from agda-polynomial-algebra; agda-math is not needed. Source theorems for each result are cited in the module headers and in the textbook section for that result.
| [`Arithmetic.ShtukaBudget`](../src/Arithmetic/ShtukaBudget.agda) | `Budget.budget`: δ_p(vu,S) ≤ δ_p(v,uS) + δ_p(u,S) for integral matrices via saturation splits (drops the kernel correction of `MatrixCorrection.Coordinates.Local.length-law`). Standard lattice ℤⁿ; first stated in the Codex integration client. |
| [`Arithmetic.ShtukaExact`](../src/Arithmetic/ShtukaExact.agda) | `Exact.exact`: δ_p(vu, S) + corr = δ_p(v, uS) + δ_p(u, S), corr = p-local length of the kernel-correction index (`MatrixCorrection.Coordinates.representatives`); `zero-correction⇒additive`. Same hypotheses as `ShtukaBudget` (standard lattice ℤⁿ, integral matrices). Not proved: the abstract `LaxSquare` interface unifying the adjunction, saturation and matrix defects. |
| [`Arithmetic.DefectCalculus`](../src/Arithmetic/DefectCalculus.agda), [`Arithmetic.DefectCalculusExample`](../src/Arithmetic/DefectCalculusExample.agda) | Abstract defect calculus: composition, scalar defect δ and correction corr with δ(g∘f) + corr g f = δ g + δ f. `subadditive`, `additive-iff` (additive exactly when corr = 0), `iterated-exact`/`iterated` (triple composites), `cocycle` (corr k (g∘f) + corr g f = corr (k∘g) f + corr k g under associativity). Not proved: instances for `ShtukaExact`, `HN.AdjunctionDefect`, `Arithmetic.SaturationDefect` (these have different shapes; the ShtukaExact data has no category structure here). |
| [`Arithmetic.NullityDefect`](../src/Arithmetic/NullityDefect.agda), [`Arithmetic.NullityDefectExample`](../src/Arithmetic/NullityDefectExample.agda) | A second instance of `Arithmetic.DefectCalculus`: objects are dimensions, X ⇒ Y is a Y × X matrix over a finite field, δ is nullity and corr is the failure of additivity. `exact` follows from Sylvester's inequality `LinearAlgebra.ImageCount.Product.nullity-product` (agda-linear-algebra), so the interface's `subadditive`, `additive-iff` and `cocycle` hold for nullity. Shows the defect interface is not about lengths: its other instance `Arithmetic.ShtukaExact` corrects by a torsion length. Example over 𝔽₂: two different projections compose to zero with correction 0; a projection composed with itself has correction 1, by `refl`. |
| [`Algebra.SpecialContraction`](../src/Algebra/SpecialContraction.agda) | `SpecialContraction` (πι = 1, ιπ = 1 − dh − hd, hι = πh = h² = 0), `refl`, `dN²`, `dN²-zero`; total-module form as in TauCeti Linear/Basic.lean. |
| [`Algebra.SpecialContraction`](../src/Algebra/SpecialContraction.agda) (additions) | `Compose.composite` (h = h₁ + ι₁h₂π₁), `FromSplitting.contraction` (from h² = 0, hdh = h and a splitting of 1 − dh − hd), `Idempotent.P-idem`. |
| [`Algebra.ElementaryCancellation`](../src/Algebra/ElementaryCancellation.agda) | Gaussian elimination: R-linear d with d² = 0 on R^{k+2}, u = (d eₓ)_y invertible: `contraction` onto R^k with differential π d ι `Schur.schur`: (π d ι w)_j = (d w̃)_j − ((d w̃)_y u⁻)(d eₓ)_j, the Schur-complement coefficients (TauCeti Linear/GaussianElimination.lean; Bar-Natan Lemma 4.2). |
| [`Algebra.NoncommutativeSolver`](../src/Algebra/NoncommutativeSolver.agda) | `solve`: identities in any ring by expansion into signed words and pairwise cancellation (`norm-sound`, `cancels-sound`); example `difference-of-squares`. Role of Lean `noncomm_ring` for operator identities. |
| [`Algebra.EndomorphismRing`](../src/Algebra/EndomorphismRing.agda) | `End`: additive endomorphisms of an abelian group as a ring (pointwise sum, composition), for `NoncommutativeSolver`. |
| [`Algebra.PerturbationAlgebra`](../src/Algebra/PerturbationAlgebra.agda) | In any ring, with (d+δ)² = d² and S a two-sided inverse of 1 + δh, X = Sδ: `T-inverse` ((1+hδ)(1 − hSδ) = 1), `maurer-cartan` (dX + Xd + XeX = 0, e = 1 − dh − hd). TauCeti `perturbationSeries_maurerCartan`; proofs by `NoncommutativeSolver`. |
| [`Algebra.Perturbation`](../src/Algebra/Perturbation.agda) | Basic perturbation lemma: special contraction of (M,d) onto (N,dN), δ with (d+δ)² = d², S two-sided inverse of 1 + δh, X = Sδ ⇒ `perturb`: special contraction of (M, d+δ) onto (N, dN + πXι) with ι − hXι, π − πXh, h − hXh. TauCeti `perturb`; Crainic arXiv:math/0403266. |
| [`Algebra.GeometricInverse`](../src/Algebra/GeometricInverse.agda) | In any ring: `left`, `right` ((1+a)Gₙ = 1 − (−a)ⁿ = Gₙ(1+a)), `p-zero`, `inverse` (aⁿ = 0 ⇒ 1 + a invertible). |
| [`Algebra.Perturbation`](../src/Algebra/Perturbation.agda) (finite form) | `Nilpotent.perturbed`: (δh)ⁿ = 0 supplies the inverse; finite perturbation lemma. |
| [`Algebra.TriangularNilpotent`](../src/Algebra/TriangularNilpotent.agda) | F₀ = 0, Fₙ = 1, a F_{k+1} = F_k a F_{k+1} ⇒ `lowers` (aᵏ F_k = 0), `nilpotent` (aⁿ = 0); triangular instances of the finite perturbation lemma. |
| [`Matrix.KroneckerRing`](../src/Matrix/KroneckerRing.agda) | Kronecker product additive in each factor: `⊗-+ˡ`, `⊗-+ʳ`, `⊗-negˡ`, `⊗-negʳ`, `⊗-0ˡ`, `⊗-0ʳ`. |
| [`Matrix.SquareRing`](../src/Matrix/SquareRing.agda) | `Mat n`: n × n matrices over a commutative ring as a ring. |
| [`Algebra.TensorContraction`](../src/Algebra/TensorContraction.agda) | Tensor of normalized matrix contractions (grading involution σ on the first factor): `d²`, `Homotopy.tensor-homotopy` (1 − dh − hd = e₁⊗e₂), `Square.h²`, `Full.hdh`, `Kunneth` (splitting `πι`, `ιπ`, `reduced` = (π₁d₁ι₁)⊗1 + (π₁σι₁)⊗(π₂d₂ι₂), `kunneth`). TauCeti Linear/TensorProduct.lean. |
| [`Algebra.MatrixContraction`](../src/Algebra/MatrixContraction.agda) | `act` (matrices as additive maps on column vectors), `act-·`, `contraction`: matrix data with dd = 0, πι = 1, ιπ + dh + hd = 1, hh = 0, hdh = h give a `SpecialContraction` (via `FromSplitting`). |
| [`Algebra.LinearMap`](../src/Algebra/LinearMap.agda) | `Linear` (additive + scalar compatible), `act-linear`, `∘-linear`, `matrixOf` (column j = f eⱼ), `act-matrixOf` (act (matrixOf f) = f for linear f), `Σv`, `hom-Σv`, `expand`. |
| [`Algebra.SpecialContraction`](../src/Algebra/SpecialContraction.agda) (Iso) | `Iso.contraction`: an isomorphism is a special contraction with zero homotopy onto (N, ψdφ). |
| [`Algebra.Reindex`](../src/Algebra/Reindex.agda) | `Pivot`: bijection t (0 ↦ p, 1 ↦ q) with inverse s from two transpositions; reindexing maps φ, ψ; `pivot`: the reindexed differential has D(q,p) at (1,0). |
| [`Algebra.RecursiveCancellation`](../src/Algebra/RecursiveCancellation.agda) | Discrete field: `pivot?` (decidable off-diagonal pivot search), `no-pivot` (no pivot ⇒ d = 0, via `square-zero`), `reduce`: every linear d with d² = 0 on Rⁿ has a special contraction onto (Rᵐ, 0) (`Reduced`). Bar-Natan §§3–5. |
| [`Algebra.SpecialContraction`](../src/Algebra/SpecialContraction.agda) (Homology) | For dN = 0: `rep-cycle` (ι y cycles), `witness` (cycle z = ι(πz) + d(hz)), `π-boundary`, `ι-faithful`: H(M,d) ≅ N with representatives ι, coordinates π, boundary witnesses h. |
| [`Presentation.TensorIntersection`](../src/Presentation/TensorIntersection.agda) | Finite field: `Constrained C` (R C = 0, C Sᵀ = 0), `embed` (K c Lᵀ), `coefficients` (P C Qᵀ), `preservation`, `existence`, `uniqueness`, `coefficients-embed`. Restatement of Codex [`LinearAlgebra.TensorKernel`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/TensorKernel.agda) with A = R, B = Sᵀ; zero dimensions allowed. |
| [`Presentation.ProductSubsets`](../src/Presentation/ProductSubsets.agda) | `split`/`_++_` bijection (`split-++`, `++-split`), `size-++`, grading sign `σ` with `σ-diag` (= (−1)^{ | A | }), `δ-++`, `D-++`: D(A++B, A′++B′) = D(A,A′)δ(B,B′) + σ(A,A′)D(B,B′), i.e. d = d_A⊗1 + σ_A⊗d_B; `sumV-++`, `apply-++` (action on product chains); `Chains.toPair`/`fromPair` with `to-from`, `from-to` (chain isomorphism Ĉ(𝒜⊠ℬ) ≅ Ĉ(𝒜)⊗Ĉ(ℬ), constraints identical by reindexing), `differential` (d_A⊗1 + σ_A⊗d_B on pair chains). |
| [`Algebra.AdaptedDistributive`](../src/Algebra/AdaptedDistributive.agda) | Coordinate subspaces `Mem S`: `restrict`, `meet`, `meet-left`, `meet-right`, `distribute` (Span S ∩ (Span T + Span U) ⊆ (S∩T) + (S∩U), witness x | _{S∧T} + x | _{S∧¬T∧U}): adapted basis ⇒ distributive. |
| [`Algebra.GradedRecursiveCancellation`](../src/Algebra/GradedRecursiveCancellation.agda) | `reduce-graded`: a degree-raising linear d with d² = 0 on Rⁿ (discrete field) has a special contraction onto (Rᵐ, 0) with degree-preserving ι, π and degree −1 homotopy h (`GradedReduced`: reduced grading δN). Bar-Natan §§3–5. |
| [`Presentation.NonDistributiveF2`](../src/Presentation/NonDistributiveF2.agda) | F₂³, A₁ = ker x₁, A₂ = ker x₂, L = ⟨e₁+e₂⟩: `in-meet-of-sum` (e₁+e₂ ∈ L ∩ (A₁+A₂)), `not-in-sum-of-meets` (not in (L∩A₁)+(L∩A₂)); no adapted basis. Acyclicity computed only (experiment). |
| [`Algebra.ContractionMatrices`](../src/Algebra/ContractionMatrices.agda) | For a linear contraction: matrices D, Ι, Π, H with `DD`, `ΠΙ`, `split` (ΙΠ + DH + HD = 1), `HH`, `HDH` (via `hdh-map`: h d h = h). |
| [`Algebra.GradingSign`](../src/Algebra/GradingSign.agda) | `sgn` (−1)^a on ℤ, `sgn-suc`, `sgn-pred`, `sgn²`, `e-supp`, `σ-anti`: degree ±1 maps anticommute with the grading sign entrywise. |
| [`Algebra.LinearMap`](../src/Algebra/LinearMap.agda) (contractions) | `LinearContraction`, `id-linear`, `zero-linear`, `+-linear`, `matrixOf-∘`, `matrixOf-cong`; `GradedReduced.linear` (reduce-graded returns linear ι, π, h). |
| [`Algebra.FieldKunneth`](../src/Algebra/FieldKunneth.agda) | Discrete field, graded square-zero d₁, d₂: `contraction` of d₁⊗1 + σ⊗d₂ on R^{a·b} onto R^{m₁·m₂} (ι = ι₁⊗ι₂, π = π₁⊗π₂, h = h₁⊗1 + e₁σ⊗h₂), `vanish`: reduced differential zero. H(C₁⊗C₂) ≅ H(C₁)⊗H(C₂), dims multiply; `graded`: ι, π preserve the product gradings δ₁⊗δ₂, δN₁⊗δN₂ and h lowers it (degreewise Künneth). Weibel Thm 3.6.3. |
| [`Algebra.ProductGrading`](../src/Algebra/ProductGrading.agda) | `HomogM` (entrywise homogeneity), `act-homog`, `matrixOf-homog`, product grading `_⊗δ_` (δ₁ i + δ₂ k), `⊗-homog` (A⊗B homogeneous with shift u when u(a+b) = s a + t b); `dimension`, `product-dimension` (βₙ = Σ_{p+q=n} β_p β_q counting form, via `IndicatorSum.sumI-prod`). |
| [`Lattice.JoinIrreducible`](../src/Lattice/JoinIrreducible.agda) | Finite lattice with ⊥, decidable ≤, enumeration: `join`/`join-upper`/`join-least`, `lower` (X⁻), `JI`, `JI?`, `jiBelow`, `lower-mono`, `JI-resp`, `Span.span`: x ≤ ⋁{J ∈ JI, J ≤ x} via strict valuation (no distributivity). Davey–Priestley Lemma 2.45. |
| [`Lattice.BirkhoffValuation`](../src/Lattice/BirkhoffValuation.agda) | Finite distributive lattice, repetition-free enumeration, strict modular valuation: `valuation-identity`: v(X) = v(⊥) + Σ_{J ∈ JI, J ≤ X} (v J − v J⁻); `meet-join-least` (distributivity over finite joins), `val-≈`. Peeling a maximal join-irreducible (Qwen report, checked). Birkhoff, Lattice Theory §III.3. |
| [`Lattice.FiniteSub`](../src/Lattice/FiniteSub.agda) | Enumeration closed under ∨, ∧ (`jn`, `mt`) ⇒ lattice `sub` on Fin N; `valuation`, `strict` restrict. Feeds [`Lattice.BirkhoffValuation`](../src/Lattice/BirkhoffValuation.agda) with complete = identity. |
| [`Lattice.Dedup`](../src/Lattice/Dedup.agda) | `dedup` (decidable ≈), `dedup-sub`, `dedup-covers`, `dedup-distinct` (lookup positions pairwise inequivalent). |
| [`Lattice.Generated`](../src/Lattice/Generated.agda) | `Gen` (generated sublattice with ⊥, ⊤), `meets`, `joinMeets`, `candidates`, `candidate-gen`; `Bounded`: `meets-++`, `joinMeets-++`, `joinMeets-cover`; `Normal.normal`: distributive law on generated elements ⇒ every generated element ≈ a join of meets (`meet-normal`); `Canonical.in-candidates`: every join of meets ≈ a member of `candidates`. |
| [`Lattice.DistributivityDecision`](../src/Lattice/DistributivityDecision.agda) | Decidable order: `decide : Dec DistGen` (distributive law on the generated sublattice incl. ⊥ = empty join, ⊤ = empty meet) via finite checks on join-of-meets candidates: `meetClosed?`, `lawOnE?`, `cover` (meet-closed ⇒ every generated element ≈ a candidate). |
| [`Presentation.SubspaceDistributivity`](../src/Presentation/SubspaceDistributivity.agda) | Subspaces of Fⁿ (finite field): `⊥` = ker Id, `⊤` = ker of the empty matrix, `⊥-min`, `⊤-max`, `_≤D_`; `Arrangement.decide`: distributivity of the lattice generated by A₁..A_m is decidable. |
| [`Presentation.RowComplement`](../src/Presentation/RowComplement.agda) | From `RowBasis.Factorization A`: `RS` (R S = 1), `ker-A⇒R`, `ker-R⇒A`, `part`/`part+`/`split-kernel` (c = (c − SRc) + SRc, first part in ker A), `S-injective-mod` (im S ∩ ker A = 0): columns of S span a complement of ker A. |
| [`Lattice.GeneratedEnumeration`](../src/Lattice/GeneratedEnumeration.agda) | Under `DistGen`: repetition-free `elem : Fin N → A` covering the generated lattice (`index`, `index-ok`, `elem-gen`, `distinct`), closure `jn`, `mt`, `sub`, `bot`; `Birkhoff`: valuation identity on the generated lattice. |
| [`Presentation.RelativeDimension`](../src/Presentation/RelativeDimension.agda) | ker R_L ⊆ ker R_J: M = R_L K_J, `ME`, `DE`, `span` (parametrization of ker M by E = S_J K_L, D = S_L K_J), `nullity-M` (= dim L), `rank-M` (= dim J − dim L). |
| [`Presentation.ComplementBlock`](../src/Presentation/ComplementBlock.agda) | ker R_L ⊆ ker R_J: block `C` = K_J S (n × r), `r-count` (r = dim J − dim L), `C-in-J`, `decompose` (x ∈ J ⇒ x = l + C y, l ∈ L). |
| [`Presentation.BlockSpan`](../src/Presentation/BlockSpan.agda) | Blocks C k : n × r k: `vsum′`, `InSpan P? x`, `span-0`, `span-+`, `span-mono`, `span-block`; `blocks` (concatenation), `span⇒colspace`, `blocks-in`, `span-mono-supp`, `colspace′-zero`, `vsum-diff`, `slice′`, `slice-sum`, `blockOf′`, `slice-at`. |
| [`Presentation.AdaptedBasis`](../src/Presentation/AdaptedBasis.agda) | Distributive arrangement over F_q: lattice enumeration, `block k` (complement of k⁻ in k, `r k` = dim k − dim k⁻ columns), `Below?`, `span`: every x ∈ X is a combination of the blocks of the join-irreducibles below X; `B X` (concatenated blocks), `B-in`, `rank-B` (rank = dim X), `count` (columns = dim X via valuation identity, dim ⊥ = 0), `nullity-B`, `independent`: B X is a basis of X; `block-independent`, `block-unique`, `adapted` (tag converse: for Y ⊆ X, coefficients of y ∈ Y over B X vanish on blocks J ≰ Y, so lattice elements are coordinate subspaces). `⊆-apply`, `∨-split`. |
| [`Presentation.ArrangementContraction`](../src/Presentation/ArrangementContraction.agda) | Distributive arrangement over F_q: block coordinates I, `φ`, `ψ`, `φψ`, masks `S`, `ψ-in`, `φ-in`, additive `φ-hom`, `ψ-hom`, subgroups `Asub`; `homotopy`: if every block lies below some Aᵢ, H = φ h ψ (h = `CoordinateContraction.h`) satisfies ∂H + H∂ = 1 on arrangement chains; `H-in`: H preserves arrangement chains (covered complex acyclic, explicit homotopy); `homotopy′`: general case ∂H′ + H′∂ + P = 1, P projecting onto blocks below no Aᵢ at U = ∅ (V/ΣAᵢ); `H′-in`. Also `BooleanContraction.hS-supp`, `Supp⇒zero`, `CoordinateContraction.h-in`. |
| [`Tensor.LeadDeterminant`](../src/Tensor/LeadDeterminant.agda) | Over [`Tensor.Coefficients.Laws`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Tensor/Coefficients.agda) with R, P rings: `neg`, `one`, `zero-lead`, `sgn-lead`, `Pr-lead`, `ε-lead`, `term-lead`, `box-lead`, `det-lead`: entries with Lead h ⇒ det has Lead (d·h) equal to the determinant of the coefficient-h matrix. |
| [`Tensor.RectangularDeterminant`](../src/Tensor/RectangularDeterminant.agda) | Commutative ring: `det-product-vanishes`: X : d×k, Y : k×d, k < d ⇒ det(X·Y) = 0 (Cauchy–Binet, no increasing words). |
| [`Tensor.BorderFlattening`](../src/Tensor/BorderFlattening.agda) | `border-identity`: polynomial X : d×k, Y : k×d with every entry of X·Y of leading coefficient (degree h) equal to the identity ⇒ d ≤ k (1 ≠ 0). Constructive border rank ≥ flattening rank; `border-cut`: Codex `Approx T h r` + r′×r′ identity block across a cut ⇒ r′ ≤ r (`left`, `right`, `value-cat`). |
| [`QEC.SupportCalculus`](../src/QEC/SupportCalculus.agda) | Finite field: `wt`, `rows`, `wtM`, `wt-pos`, `contract-rows`, `rows-weight`, `contract-weight` (wt(ψh̄) ≤ wtM ψ: P_h̄ does not increase weight), `distance-transport` (weight-nonincreasing, nontriviality-preserving maps transport distance lower bounds); `∂`, `contract-chain` ((∂ψ)h̄ = δ₁(ψh̄) for δ₂ᵀh̄ = 0), `contract-cycle`, `contract-boundary`, `product-lower-bound` (d₁ ≤ wt ψ given dual witnesses; witness existence not formalized), `outer-weight` (wtM(xyᵀ) = wt x · wt y), `coord` (⟨ψ, h₁⊗h₂⟩), `coord-boundary` (vanishes on boundaries for cocycles), `check-row`, `check-weight` (row (i,j) of ∂ has weight ≤ wt(δ₁ row i) + wt(E column j): w ≤ w₁ + w₂). Bravyi–Hastings §3–§4. |
| [`QEC.ChainIsoDistance`](../src/QEC/ChainIsoDistance.agda) | F₂⁴: δ_c = E₀₁ and J (all ones) square-zero, conjugate (`intertwine`, `Ui-U`, `U-Ui`); δ_c has a weight-1 nontrivial cycle, J has none and a weight-2 one: chain isomorphism does not preserve distance ([[4,2,1]] vs [[4,2,2]]). |
| [`Algebra.KunnethCore`](../src/Algebra/KunnethCore.agda) | `Core`: from linear contractions Kᵢ onto zero differentials and σ (σσ = 1, anticommuting with d₁ and h₁): contraction of d₁⊗1 + σ⊗d₂ onto R^{m₁m₂} (`contraction`, `vanish`). Any commutative ring. |
| [`Algebra.Char2Kunneth`](../src/Algebra/Char2Kunneth.agda) | 1 + 1 = 0, ungraded square-zero d₁, d₂: σ = 1 (`double`), contraction of d₁⊗1 + 1⊗d₂ onto R^{m₁m₂}: single-sector product k = H₁H₂ (Bravyi–Hastings). |
| [`Algebra.KroneckerApply`](../src/Algebra/KroneckerApply.agda) | `kron-apply`: ((A⊗B)v)(i,k) = Σₐ A i a Σ_b B k b v(a,b); `contract-cycle`: ((D₁⊗I) ⊞ (I⊗D₂))v = 0 and K·D₂ = 0 ⇒ Σ_b K k b v(·,b) is a D₁-cycle. |
| [`Algebra.SpecialContraction`](../src/Algebra/SpecialContraction.agda) (π-detects) | For dN = 0: a cycle with π z = 0 equals d(h z). |
| [`QEC.ProductDistance`](../src/QEC/ProductDistance.agda) | Discrete field, 1+1 = 0, square-zero d₁, d₂: `weight-contract` (contraction along the second factor does not increase weight); `Bound.product-distance`: if every nontrivial d₁-cycle has weight ≥ d, so does every nontrivial cycle of d₁⊗1 + 1⊗d₂ (dual witness from the Künneth contraction); `outer`, `outer-wt`, `Upper.product-upper` (x ⊗ y nontrivial, weight wt x · wt y: d ≤ d₁d₂). Bravyi–Hastings. |
| [`Algebra.SpecialContraction`](../src/Algebra/SpecialContraction.agda) (Canonical) | For dN = 0, d² = 0: `dhd`, `hdh`, projectors ιπ, hd, dh idempotent (`PH-idem`, `PA-idem`, `PB-idem`) and orthogonal (`PH-PB`, …): C = im ιπ ⊕ im hd ⊕ im dh with d = [[0,0,0],[0,0,1],[0,0,0]] (coordinate-free single-sector canonical form, Bravyi–Hastings §1). |
| [`Presentation.ProductArrangementChains`](../src/Presentation/ProductArrangementChains.agda) | Finite field: `stackU` (subset-stacked constraints), `ProductConstrained` (Rᵢ C = 0, i ∈ I; C Sⱼᵀ = 0, j ∈ J), `to-constrained`/`from-constrained` (equivalent to `TensorIntersection.Constrained`), `chain-values` (admissible values are K_I c L_Jᵀ), `values-admissible`: with `ProductSubsets.Chains`/`differential`, Ĉ(𝒜⊠ℬ) ≅ Ĉ(𝒜)⊗Ĉ(ℬ) as constrained chain modules. |
| [`Presentation.ProductChainDifferential`](../src/Presentation/ProductChainDifferential.agda) | Finite field: `differential-admissible` (the product differential Σ D(A,A′)C(A′,B) + Σ σ(A,A′)Σ D(B,B′)C(A′,B′) maps admissible chains to admissible chains), via `σ-sup`, `D-sup` and closure of the constraint predicates (`Pl-closed`, `Pr-closed`, `msum-closed`). `coefficient-differential`, `embed-differential` (the embedding c ↦ K_A c L_Bᵀ intertwines the coefficient differential with the product differential). `coefficient-differential-sum`: (d̂c)(A,B) = Σ_{A′} D(A,A′) Θ c(A′,B) + Σ_{A′} σ(A,A′) Σ_{B′} D(B,B′) Θ c(A′,B′), where Θ is the change of basis (coefficients at (A,B) of the expansion at (A′,B′)); `Φ-add`, `Φ-sc`, `Φ-sum` (linearity of X ↦ (P·X)·Q′). `Θ-factor`: Θ c = (Coord_A·K_{A′}) c (K_{B′}ᵀ·Coord_Bᵀ). Remaining: the graded Künneth consequence. |
| [`Algebra.ReducedOperator`](../src/Algebra/ReducedOperator.agda) | Split x = Wx + W>x, d² = 0, S> = W d(W> M): `wd-S` (δ′ = W d well defined on V/S>), `wd²-S` ((δ′)² = 0 mod S>), `wd-injective` (goodness ⇒ W d injective on V>), `Φ-cycle`, `Φ-boundary`, `Φ-injective`, `Φ-surjective` (H(δ′) ≅ H(δ) via x ↦ Wx, goodness and W W> = 0). Bravyi–Hastings Lemmas 7–9. |
| [`Arithmetic.ValuationUniqueMinimum`](../src/Arithmetic/ValuationUniqueMinimum.agda) | `unique-minimum`: in a finite list of naturals, if one term a has exponent e and all others strictly higher exponent (before and after a), the sum has exponent e. Corollary of `ValuationSum.sum-higher` (T9 of the degeneration report). |
| [`Lattice.PairingMonotone`](../src/Lattice/PairingMonotone.agda) | Summation by parts on tables r : ℕ → ℕ → ℤ: `abel` (pair γ δ r = Σ Δδⱼ Δγᵢ rᵢⱼ when r vanishes on the four boundary lines), `pair-nonneg`, `pair-monotone` (equal boundary, interior b ≤ a, nondecreasing weights, any sign ⇒ pair b ≤ pair a): the pairing rises under specialization (report degen_semicontinu T5(2)). Table level only; linking to [`Lattice.JointGrade`](../src/Lattice/JointGrade.agda)/[`Lattice.Polarization`](../src/Lattice/Polarization.agda) and to T3 families is open. |
| [`Lattice.PairingMonotoneExample`](../src/Lattice/PairingMonotoneExample.agda) | Tables of V = k², F = ⟨e₁⟩, G(t) = ⟨(1,t)⟩: r0 ≥ rK; joint grade w(0,0) rises 0→1 while w(0,1) falls 1→0 with equal row sums (no semicontinuity of grades, T4); pairing with weights (−1,1) rises −2→2 (T5 opposition lost). Checked by evaluation; the tables are computed by hand in the report. |
| [`Lattice.PairingChain`](../src/Lattice/PairingChain.agda) | Single-chain tables r i j = c (i ⊔ j): `w-above`, `w-below`, `w-diag` (joint grade vanishes off the diagonal, w i i = cᵢ − cᵢ₊₁), `norm-chain` (‖f‖² = Σ γᵢ²(cᵢ − cᵢ₊₁)), `norm-const` (norm depends only on weights and step dimensions; T5(1)), `row-sum`, `col-sum` (margins of the joint grade telescope to boundary differences: fixed along a family with fixed boundary dimensions; T4(3)). Table level only; no link yet to families of subspaces or to [`Lattice.JointGrade`](../src/Lattice/JointGrade.agda). |
| [`Lattice.PairingBridge`](../src/Lattice/PairingBridge.agda) | `joint-grade-is-w`: for ascending chains in a modular ℕ-valued lattice, the cell multiplicity `JointGrade.Chains.m` equals the mixed second difference `PairingMonotone.w` of the table r i j = val (Aᵢ ∧ Bⱼ); the Abel/pairing/norm results of `PairingMonotone` and `PairingChain` therefore apply to joint grades of modular chains. [`Lattice.Polarization`](../src/Lattice/Polarization.agda) (D₂) is not yet connected. |
| [`Lattice.PairingPolar`](../src/Lattice/PairingPolar.agda) | `pair-agree`: `Polarization.pair` (Σ mᵢⱼ hᵢ gⱼ) equals `PairingMonotone.pair` when m is the joint grade of the table r on the box; `D2-is-D₂`: `Polarization.D2` = `D₂ ‖f‖² ‖g‖² (pair r)`, so D2 falls and the opposition defect rises with the pairing along a specialization. |
| [`Algebra.LevelNilpotent`](../src/Algebra/LevelNilpotent.agda) | Conditional Case C (atg_11_2 §1 C): linear a on Rⁿ with level function lev < N whose matrix entries vanish when lev i ≤ lev j: `step` (supports on levels ≥ m go to ≥ m+1), `nilpotent` (a^N = 0 in End, bound N = number of levels), `Perturbed` (Algebra.Perturbation.Nilpotent.perturbed with that bound for a = δh). The concrete matching and the level condition for a given construction are source-dependent obligations, not supplied. |

## Results in agda-linear-algebra used by ATG (branch `atg11-rank-count`)

| Module | Result and limitations |
|---|---|
| [`LinearAlgebra.RankCountClosed`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankCountClosed.agda) | `closed m n R : N m n R * F R R ≡ F m R * F n R` (rank-R matrices over 𝔽_q, division-free, F m R = ∏_{i<R}(qᵐ − qⁱ) in ℤ). |
| [`LinearAlgebra.GeneralLinear`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/GeneralLinear.agda) | `gl-card : + length (GLs n) ≡ F n n`; `invertible⇔rank`. |
| [`LinearAlgebra.GaussianBinomial`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/GaussianBinomial.agda) | `grassmann-count : + rref-count n r * F r r ≡ F n r`. |
| [`LinearAlgebra.FactorizationTorsor`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/FactorizationTorsor.agda) | `G-unique`, `factorization-change`: rank factorizations form a GL_r-torsor. |
| [`LinearAlgebra.SquareZeroFormula`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/SquareZeroFormula.agda) | `square-zero-count : + #S * F L L ≡ F M L * F (M ∸ L) L`; hypothesis `RREF M L`, L ≤ M. |
| [`LinearAlgebra.SquareZeroGroupOrder`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/SquareZeroGroupOrder.agda) | `group-order-form`: N· | GL_H | · | GL_L | ·q^(L²+2LH) = | GL_M | for M = 2L+H. |
| [`LinearAlgebra.SquareZeroKernelBound`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/SquareZeroKernelBound.agda), [`LinearAlgebra.SquareZeroKernelWeight`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/SquareZeroKernelWeight.agda) | `random-kernel-bound(-weight)`: badCount · (q^M − 1) ≤ | ball | · (q^{M−L} − 1) · #S, ball = nonzero vectors of weight ≤ t. |
| [`LinearAlgebra.SquareZeroKernelProbability`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/SquareZeroKernelProbability.agda) | ℚᵘ form `random-kernel-probability` (denominators positive by hypothesis). |
| [`LinearAlgebra.SquareZeroExists`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/SquareZeroExists.agda), [`LinearAlgebra.SquareZeroNonempty`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/SquareZeroNonempty.agda) | model square-zero matrix of rank L in dimension L+(L+H); `sizeS-pos`. |
| [`LinearAlgebra.AdaptedBasis`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/AdaptedBasis.agda), [`LinearAlgebra.Reindex`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/Reindex.agda), [`LinearAlgebra.AdaptedBasisReindex`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/AdaptedBasisReindex.agda) | `conjugate-to-model`: every square-zero δ of rank r equals G·X·G⁻¹ with the model X over Fin (r+(r+ν)). |
| [`Matrix.MinorLifting`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/MinorLifting.agda), [`Matrix.FixedRankFamily`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/FixedRankFamily.agda), [`Matrix.IntersectionSemicontinuity`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/IntersectionSemicontinuity.agda) | Minors lift along ring homomorphisms; `intersection-usc`: lower bounds on dim(col A ∩ col B) persist under specialization (determinantal rank only). |

## Evaluation at distinct nodes and SmallWood-style views

| Module | Result and limitations |
|---|---|
| [`Arithmetic.RectangularVandermonde`](../src/Arithmetic/RectangularVandermonde.agda) | `right-inverse : Vw · Nw ≋ I` and `surjective`: for d unit-separated nodes (`Sep`; over a field, distinct nodes) and d + k coefficients, every table of d values is the evaluation of an explicit polynomial (interpolant padded with zeros). Square case and injectivity on d coefficients: [`Arithmetic.VandermondeInverse`](../src/Arithmetic/VandermondeInverse.agda) (`VN`, `NV`, `V-inj`); injectivity with at least as many nodes as coefficients: `Polynomial.Roots.roots-bound`. Limitation: nodes must satisfy `Sep` (unit differences). |
| agda-probability (unmerged branch `smallwood-affine-view`) `Matrix.ImageFactorization` | `image⇒factor`, `factor⇒image`: im A ⊆ im M (every column A·V equals M·Y) iff A = M·T. Any semiring; explicit T from the witnesses for unit columns. |
| agda-probability (unmerged branch `smallwood-affine-view`) `Probability.AffineViewTranslation` | `translate-view`, `translate-view-constrained`, `shift-from-factor`: for views A·w + M·r with r uniform on Kᶜ (K finite commutative ring), if A·w′ = A·w + M·t then the test sums of the views of w and w′ are equal; with coins conditioned on C·r = c₀ the same holds when C·t = 0. Finite-count identities; no complexity claim. |

## Graded Künneth, flag tables and rank (ATG and agda-linear-algebra)

| Module | Result and limitations |
|---|---|
| [`Presentation.GradedKunnethBridge`](../src/Presentation/GradedKunnethBridge.agda) | `tensor-differential`: the product coefficient differential is d₁⊗1 + σ⊗d₂ on flat vectors; `product-contraction`, `product-vanish`: it contracts onto R^{m₁m₂} with zero differential. Finite field. |
| [`Presentation.ValueHomology`](../src/Presentation/ValueHomology.agda) | For admissible value families: `cls-rep`, `rep-cycle`, `cls-boundary`, `cycle-boundary` (an admissible cycle of class zero is a boundary of an admissible family), `rep-faithful`. `decomposition`: z = rep(cls z) + dC w. |
| [`Presentation.GradedKunnethDegrees`](../src/Presentation/GradedKunnethDegrees.agda) | `degree-formula`: number of product classes of degree d is Σ_i count δN₂ (d − δN₁ i). Degree compatibility: `ValueHomologyDegree`. |
| [`Algebra.DegreeCount`](../src/Algebra/DegreeCount.agda) | `count-⊗`: count of degree d in a product grading is Σ_i count δ₂ (d − δ₁ i). |
| [`Lattice.PermutationTable`](../src/Lattice/PermutationTable.agda) | For a `Table n R`: rows and columns of the mixed difference sum to 1, giving an injective u; `rank-step`: R i k + [u i < k] = 1 + R (i+1) k. |
| [`Presentation.CoordinateKernel`](../src/Presentation/CoordinateKernel.agda) | `nullity-diag`, `nullity-stack`, `coordinate-flags`: dim(F_i ∩ G_j) of coordinate flags is the number of unmasked coordinates. |
| [`Lattice.FlagTableRealization`](../src/Lattice/FlagTableRealization.agda) | `flag-table`: two complete flags, each given by one equation per step, form a `Table`. `self-minimum`: dim(F_i ∩ G_j) ≤ dim(F_i ∩ F_j), so G = F is the minimum in the order of `TableBruhat`. |
| [`Lattice.FlagEquations`](../src/Lattice/FlagEquations.agda) | `flag-equations`: every complete flag (decreasing kernels with dim F_i + i = n) is cut out by one equation per step; `intersection`: its intersection dimensions are those of that table. |
| [`Lattice.FlagCertificates`](../src/Lattice/FlagCertificates.agda) | `step-certificate`, `step-form`: the one-equation-per-step presentation of F_i has an equality certificate with H_i and the same reduced echelon form. |
| [`Lattice.BruhatCriterion`](../src/Lattice/BruhatCriterion.agda) | `criterion`: the closure of transposition steps raising inversions equals the rank-table order (Björner–Brenti, *Combinatorics of Coxeter Groups*, Theorem 2.1.5, as quoted in secondary notes). |
| [`Lattice.TableBruhat`](../src/Lattice/TableBruhat.agda) | `perm`, `complement`, `table-criterion`: u_T ≤B u_T′ iff the table of T′ is entrywise at most that of T. |
| [`Presentation.ValueHomologyDegree`](../src/Presentation/ValueHomologyDegree.agda) | `cls-degree`, `rep-degree`: total size k corresponds to degree −k. |
| agda-linear-algebra [`LinearAlgebra.KernelEquality`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/KernelEquality.agda) | `kernel-⊇`: nested kernels of equal dimension are equal. |
| agda-linear-algebra [`LinearAlgebra.MinorRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/MinorRank.agda), [`LinearAlgebra.IntersectionRank`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/IntersectionRank.agda) | r ≤ rank M iff a nonzero r×r minor exists; `intdim⇔rank`. |
| agda-linear-algebra [`LinearAlgebra.RankSemicontinuity`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/LinearAlgebra/RankSemicontinuity.agda) | `rank-lift`, `intersection-rank-usc` for a ring homomorphism into a finite field. |

## Finite crossings and conditional prices

A crossing tests two equalities at once. Its entry at `((i,j),(y,z))` is
δ(i,j)δ(y,z). A cut pairs (i,y) with (j,z) and sums products over a shared
index. Reversing y and z changes the pairing.

* [Arithmetic.Crossing](../src/Arithmetic/Crossing.agda) works over any commutative semiring.
  Given A + B equal to the crossing, `split` factors A and the reversal of B.
  Each cut uses m·n indices. In `factor-law` the left factor selects the row
  numbered by (i,y), so the sum returns exactly that row's entry.
  `embedding` and `restrict` preserve any such certificate under an injection
  on the first wire. `branches` lets `Arithmetic.WireRewrite.substitute` contract
  both branches against arbitrary finite weights.
* [Arithmetic.CrossingRowMap](../src/Arithmetic/CrossingRowMap.agda) composes a matrix `B`
  onto the first wire's left factor (`row`) and proves `row-entry`: evaluating the
  composed cut equals the sum of `B i t` against the original evaluation at `t`. A
  constructive counterpart of
  [`Factors.rowMap_entry`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionFactor.lean),
  by `*-distribˡ-sum`, `*-distribʳ-sum` and `∑-comm` from `Matrix.Base`.
  [Arithmetic.CrossingRowMapExample](../src/Arithmetic/CrossingRowMapExample.agda) checks a
  row swap on a two-row cut by computation.
* [Arithmetic.CrossingInverse](../src/Arithmetic/CrossingInverse.agda): `Paired C f g` replaces
  δ(i,j) in the crossing by `C i j`, so `Works f g` is `Paired I f g`. `row-paired` shows that
  `row B` on both cuts turns a pairing by `C` into a pairing by `B · C`, by `row-entry` on each
  cut, `∑-distrib-+` and associativity. `invert` concludes `Works (row B f) (row B g)` from
  `B · C ≋ I`. Only a left inverse is assumed; no determinant or field is used. This is the
  row-map step of
  [`exists_integral_factors`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionFactor.lean).
  [Arithmetic.CrossingInverseExample](../src/Arithmetic/CrossingInverseExample.agda) pairs by the
  two-element swap with an empty second cut: the pair fails `Works`, and after the swap row map
  it satisfies `Works`.
* [Arithmetic.TensorCharge](../src/Arithmetic/TensorCharge.agda) defines
  `Charge P T p` as a bound P(T) ≤ p conditional on T being nonzero.
  Prices are natural numbers. `charge-pull`, `charge-contract` and `pointwise`
  require the corresponding restriction inequalities. `mul` uses a product
  upper bound and `pipeline` specializes it to sequential work budgets.
  Given decidable zero tests for both summands, price compatibility with
  pointwise equality and the nonzero sum law, `winner` selects a nonzero
  summand whose price plus the penalty covers the sum. Hence `add` bounds
  the sum by the larger budget plus the penalty.
* [Arithmetic.CrossingCharge](../src/Arithmetic/CrossingCharge.agda) proves
  `compose` by matrix associativity and `charge-kernel` for kernels with a
  supplied price inequality. `crossing` applies the sum bound to a certified pair.
* [Arithmetic.CrossingExample](../src/Arithmetic/CrossingExample.agda) splits
  the binary crossing according to i. Each diagonal sample activates one
  branch, giving contributions 2 and 3. Run
  `agda --safe --without-K src/Arithmetic/CrossingExample.agda`.
  [Crossing.scala](../examples/Crossing.scala) checks all 16 entries independently
  with `scala-cli run examples/Crossing.scala`. It is a finite test, not verified extraction.
* [Arithmetic.CrossingRank](../src/Arithmetic/CrossingRank.agda), over a finite field on `Fin q`:
  `flatten f` reshapes `eval f` as a square matrix on the combined row index (i,y) and column
  index (j,z) of a `Quad m n`, and `bound : Solve.rank (flatten f) ≤ channels f` factors it through
  the r channels of `f` with `LinearAlgebra.RankSum.rank-through`. This bounds the rank of one cut
  of `Works f g`, not a minimality claim; the companion cut `g`, evaluated at `rev q`, mixes the row
  and column halves of the quad and is not of the same factored form, so no rank bound for it is
  proved here. [Arithmetic.CrossingRankExample](../src/Arithmetic/CrossingRankExample.agda) checks a
  one-channel crossing over `𝔽₂` where the bound is tight, by computation.

These are constructive counterparts of
[Cut.eval, Works, Works.sub and FieldLogPrice.Charge](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/WireGeometry/Crossing.lean)
and the kernel calculation in
[Layout.Res.trans](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Layout/Restrictions.lean).
The full-row construction is an elementary alternative for unrestricted sizes.

**Remaining gaps.** Finite obligations include layout locality, purity of
composite kernels, wire routing and the fermionic decomposition with smaller
index sets. The price inequalities are hypotheses. No model of FieldLogPrice
or proof of its power and wire laws is supplied. The real logarithmic size
estimates in `shifted`, asymptotic bounds in `unbalanced` and the metric
conclusion of `FieldLogPrice.crossing` remain outside these results.
Explicit Fin indices and zero decisions replace arbitrary finite enumerations
and classical case splits.

## Arithmetic bookkeeping: energy, splits, corrections and projections

| Module | Result |
|---|---|
| [`Arithmetic.DenominatorLoss`](../src/Arithmetic/DenominatorLoss.agda) | `denominator-loss`: for `b ≤ q`, a residual `z = 2^q · g` scaled by any integer `a` gives `a·z = 2^b·(2^(q−b)·(a·g))`; `denominator-loss-boundary` (`b = q`); `denominator-loss-sum`, the same for a finite sum `Σ aᵢgᵢ` at common `b`, `q`. Ring identity `2^q = 2^b·2^(q−b)` composed with associativity and commutativity; reuses `^-+` from `Matrix.DivisibilityBudget`. |
| [`Arithmetic.MeanBlock`](../src/Arithmetic/MeanBlock.agda) | For `c : Fin (suc m) → ℕ`: `least` (an `argmin` entry is ≤ every entry); `mean-block`: `v · Σc ≤ n · u` implies `v · c(argmin c) ≤ u` (a least entry is at most the mean `u/v`, stated without division); `mean-index`, the dependent-pair form. Nonemptiness of the family is required; positivity of `v` is not. |
| [`Arithmetic.MinorExponent`](../src/Arithmetic/MinorExponent.agda) | `minor-exponent-∣`: for `j ≤ R`, `2^(c·(s∸R)) ∣ 2^(c·(s∸j))·x`; `minor-exponent-sum-∣`, the same for a sum of such terms with one shift `j i ≤ R` and multiplier `x i` per index. Instances of `Matrix.DivisibilityBudget`'s `^-∣` and `∣-sum` over ℤ, with `c` taken directly (a caller instantiates `c := q + b`). |
| [`Arithmetic.EnergyScale`](../src/Arithmetic/EnergyScale.agda) | `energy-scale`: `energy (t · A) ≡ t² · energy A` for integer matrices, `energy` being `Matrix.Frobenius.energy` (agda-linear-algebra, pinned commit `e1633a8a3b0fa7303aada1072b2a004b98fa9303`) instantiated at the integers. |
| [`Arithmetic.EnergyIdentity`](../src/Arithmetic/EnergyIdentity.agda) | `trace-identity`: `tr (I {r}) ≡ r`; `energy-⊗-identity` (named `energy-identity` for `I` itself): `energy (I {r}) ≡ r` and, for any integer matrix `J`, `energy (J ⊗ I) ≡ energy J · r` via `Matrix.Frobenius.energy-product`. |
| [`Arithmetic.EnergyBinary`](../src/Arithmetic/EnergyBinary.agda) | `energy-binary`: for a `{0,1}`-valued integer matrix (`Binary`), `energy A ≡ entrySum A`, since `0² = 0` and `1² = 1`; `ones`, `ones-binary`, `energy-ones`: the all-ones `m×n` matrix has energy `m·n`. |
| [`Arithmetic.EnergyPolarization`](../src/Arithmetic/EnergyPolarization.agda) | `energy-polarization`: `energy (X − Y) + 2 · tr (X · Yᵀ) ≡ energy X + energy Y`, the matrix form of the law of cosines `‖x−y‖² + 2⟨x,y⟩ = ‖x‖² + ‖y‖²`; entrywise from `(x−y)² + 2xy = x² + y²`. Mathlib counterpart: `norm_sub_sq_real` (`Mathlib/Analysis/InnerProductSpace/Basic.lean`). |
| [`Arithmetic.EnergyParallelogram`](../src/Arithmetic/EnergyParallelogram.agda) | `energy-parallelogram`: `energy (X + Y) + energy (X − Y) ≡ 2 · (energy X + energy Y)`; `energy-nonneg`; `energy-add-bound`: `energy (X + Y) ≤ 2 · (energy X + energy Y)`. Matrix form of the parallelogram identity (Mathlib `norm_add_sq_add_norm_sub_sq_eq_two`). `add-L`, `add-residual-bound` apply it to sums of `Integer.TwoError.Split` corrections. |
| [`Arithmetic.SharedBlockEnergy`](../src/Arithmetic/SharedBlockEnergy.agda) | `energy-ones-⊗-identity`: `energy (ones a b ⊗ I {r}) ≡ a·b·r` (the "shared block" pattern — the all-ones `a×b` matrix tensored with `Iᵣ` — has energy equal to its number of unit entries); `energy-ones-⊗-identity-power`: its `k`-th Kronecker power has energy `(a·b·r)^k`. Composes `Arithmetic.EnergyBinary.energy-ones`, `Arithmetic.EnergyIdentity.energy-⊗-identity` and `Matrix.Frobenius.energy-power`. |
| [`Arithmetic.EvenRadixError`](../src/Arithmetic/EvenRadixError.agda) | For an even radix `D = 2k ≥ 2` and `n` places: `Dⁿ ∣ z ⇒ 2ʰ ∣ z` for every `h ≤ n`, and `2ʰ ≤ Dⁿ`, both by the factorization `Dⁿ = 2ⁿ·kⁿ` transported along `∣-trans`/`^-∣` of `Matrix.DivisibilityBudget`. |
| [`Arithmetic.ProductPerturbation`](../src/Arithmetic/ProductPerturbation.agda) | `product-perturbation`: for pairs `(xᵢ,yᵢ)` with `∣xᵢ∣,∣yᵢ∣ ≤ B` and `∣xᵢ−yᵢ∣ ≤ e`, `∣x₁⋯xₙ − y₁⋯yₙ∣ ≤ n·e·B^(n∸1)`, by telescoping `x·X − y·Y = (x−y)·X + y·(X−Y)` (`telescope`) and induction; reuses `Arithmetic.HeightCalculus.bound-+`, `bound-*`, `bound-mono`. |
| [`Arithmetic.CorrectionWidth`](../src/Arithmetic/CorrectionWidth.agda) | For a list of positive-width, three-tagged (`ordinary`/`high`/`low`) correction items: `total-split`: the total width equals the sum of the per-tag widths; `length-≤-total`: the item count is at most the total width (positivity needed); `high+low-≤-2*a` combines two per-tag bounds into `high-sum + low-sum ≤ 2·a`. Elementary list combinatorics for correction-budget accounting, not a port of an external theorem. |
| [`Arithmetic.HighCorrectionProduct`](../src/Arithmetic/HighCorrectionProduct.agda) | `high-correction-product-∣`: if `2^eᵢ ∣ xᵢ` for every entry of a `List (ℤ × ℕ)` of (factor, exponent) pairs, then `2^(Σeᵢ) ∣ Πxᵢ`, by `∣-*` telescoped with `^-+` (`Matrix.DivisibilityBudget`), empty list as base case; the result also holds at any smaller exponent `k ≤ Σeᵢ` (via `∣-trans` through `^-∣`). Pairing factors with their exponents in one list avoids an equal-length side condition. |
| [`Arithmetic.TemplateProduct`](../src/Arithmetic/TemplateProduct.agda) | For a list of `Entry`, each either an `ordinary` decomposed factor (`Arithmetic.TemplateRemainder`) or a `high` factor carrying a `Divides2^` witness (`Arithmetic.HighCorrectionProduct`): `product-split`: the product is the ordinary subproduct `T` times the product of the high factors; `template-product`: the product equals `T · (c · 2^E)` for some integer `c`, `E` the sum of the high exponents; `template-product-bound`: `∣T∣ ≤ Π(Mᵢ + eᵢ)`. |
| [`Arithmetic.WindowPartition`](../src/Arithmetic/WindowPartition.agda) | For a weight `f : ℤ → ℤ` and nonnegative `z, w`, the exponent axis splits into `below`/`middle`/`above` ranges around `[−z−w, z)`; `reconstruct`: a finite-list sum equals the sum of its three restrictions (`totalSum`, `belowSum`, `middleSum`, `aboveSum`); `middle-bound`: for a list no longer than the window width `2z+w`, the middle sum is bounded by `(2z+w)·M` from an entrywise bound `M`; `middle-empty`: the window vanishes at `z = w = 0`. Source: Arithmetic tensor geometry (December 11, 2026), §9.2. |
| [`Arithmetic.LowErrorDot`](../src/Arithmetic/LowErrorDot.agda) | `bound-dot-∈`: `∣xs · ys∣ ≤ n·b·c` from entrywise bounds `b`, `c` on `xs`, `ys` of length `n` (membership-quantified version of `Arithmetic.HeightCalculus.bound-dot`, whose universally-quantified premises can never be supplied — `uniform-bound-absurd`). `low-error-dot`: dyadic form with `b = 2^a`, `c = 2^c′`, `n ≤ 2^h`, giving the bound `2^((a+c′)+h)`. `low-error-dot-cleared`: the precision form of Arithmetic tensor geometry §9.2, a dot product with weights of absolute value ≤ `2^a` and length ≤ `2^h` costs `a + h` bits of precision over a cleared denominator. |
| [`Arithmetic.ProjectionAbel`](../src/Arithmetic/ProjectionAbel.agda) | `projection-abel`: unconditional discrete Abel summation (summation by parts) for `E 0 ≡ 0`, `Σ_{j<n} g j·(E(j+1) − E j) ≡ g n·E n + Σ_{j<n} (g j − g(j+1))·E(j+1)`, with no monotonicity or sign hypothesis — those are only needed to turn `Finite.Abel.abel`'s identity into an inequality. Cf. T. Apostol, *Mathematical Analysis*, 2nd ed., Thm. 8.27. |
| [`Arithmetic.ProjectionTies`](../src/Arithmetic/ProjectionTies.agda) | Sharpens `Arithmetic.ProjectionAbel.projection-abel`: for nonincreasing `g` and two prefix sequences `E`, `E′` with `E 0 ≡ E′ 0 ≡ 0`, `E n ≡ E′ n`, and agreement right after every strict drop of `g` below `n`, the Abel-summation correction sums agree — ties of `g` (`g(j+1) ≡ g j`) contribute nothing, so `E`, `E′` may disagree freely there. |
| [`Arithmetic.ExteriorScore`](../src/Arithmetic/ExteriorScore.agda) | `score n t k = Σ_{i<n} t i · k i` (Appendix B of the arithmetic tensor geometry preprint); `score-+` (additivity in the degree vector); `score-bound`: a uniform bound `M` on `n` signed scores bounds the weighted sum by `M` times the total degree; `score-bound-uniform` specializes to a uniform degree vector, giving `score n t (λ _ → r) ≤ M·(r·n)`. |
| [`Arithmetic.SectorCrossings`](../src/Arithmetic/SectorCrossings.agda) | For a list of bigraded sectors `(k,l)`: `crossings xs = Σ_{j<i} kᵢ·lⱼ`, the Koszul exponent of reordering `Πᵢ(aᵢ⊗bᵢ)` into `(Πᵢaᵢ)⊗(Πᵢbᵢ)`; `crossings-snoc` (dual recursion on the last sector); `crossings-++`: `c(xs++ys) = c(xs) + c(ys) + sumL(xs)·sumK(ys)`; `sign-++`: the corresponding multiplicativity of `(−1)^c` via `Arithmetic.FermionPascal.alt-+`. |
| [`Arithmetic.SectorParity`](../src/Arithmetic/SectorParity.agda) | For an abstract ℕ-bilinear crossing count `c` (biadditive in each argument) on degree vectors with addition `_⊕_`: `crossing-rearrange`: `c(k,l) + c(k⊕l,m) ≡ c(l,m) + c(k,l⊕m)`, from biadditivity and ℕ-addition laws alone; `crossing-rearrange-sign`, `sign-reassociate`: the induced reassociation of the Koszul sign `(−1)^c`. Generalizes `Arithmetic.SectorCrossings.crossings-++` one level up, independent of any concrete representation of degree vectors. |
| [`Arithmetic.OccupationAppend`](../src/Arithmetic/OccupationAppend.agda) | `degree-++`: `degree` is a monoid homomorphism `(State,++,[]) → (ℕ,+,0)`; `weightFrom-++`: the suffix `y` of `x++y` is weighed from offset `p+m` (`m` the length of `x`); `energy-++`: `energy (x++y) ≡ energy x + weightFrom m y`. Both by induction on `x`, following `Arithmetic.FermionBasis.degree` and `Arithmetic.FermionEnergy.weightFrom`. |
| [`Group.ObservationExchange`](../src/Group/ObservationExchange.agda) | For homomorphisms `o : G → H`, `p : G → K` of finite groups: `exchange`: `∣im⟨o,p⟩∣ ≡ ∣im⟨p,o⟩∣`, by splitting both image counts into iterated sums over a product setoid (`Group.FiniteProduct.sum-⊗`), swapping summation order (`Probability.Finite.total-swap`) and the conjunction under the existential (`∧-comm`); `cross`: `∣im o∣·∣p(ker o)∣ ≡ ∣im p∣·∣o(ker p)∣`, both sides counting the index `∣G : ker o ∩ ker p∣`, via `exchange` and `Group.SuccessiveObservationsChain.step`. |
| [`Arithmetic.SplitToleranceScale`](../src/Arithmetic/SplitToleranceScale.agda) | `energy-L-rescale`, `energy-Y-rescale`: scaling a `Integer.TwoError.Split d Y` by `t` (`Arithmetic.SplitRescale.rescale`) scales the energy of its low error `L` and of `Y` by `t²` (`Arithmetic.EnergyScale.energy-scale`); `Within-rescale`: the relative-tolerance predicate `Within u v` (`(suc v)²·energy L ≤ u²·energy Y`) is invariant under rescaling by any `t ≢ 0`, since both sides of its defining inequality scale by the same nonnegative factor `t²`. |
| [`Arithmetic.SplitSandwich`](../src/Arithmetic/SplitSandwich.agda) | For `P : Split d Y` (`Integer.TwoError`): `right`: the right action `Split d Y → Split d (Y·N)` with approximations `A·N`, `C·N` (via `right-A`, `right-C`, `right-G`, `right-L`), obtained from `Arithmetic.SplitLeft.left` conjugated by `Arithmetic.SplitTranspose.transpose` (`Y·N = (Nᵀ·Yᵀ)ᵀ`); `sandwich`: `Split d Y → Split d ((M·Y)·N)` with approximations `M·A·N`, `M·C·N` (via `sandwich-A`, `sandwich-C`, `sandwich-G`, `sandwich-L`), composing `left` and `right`. |


## Exterior crossing and finite fermionic channels

Source: [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf),
equation (3.2), and the Fock-space Lean modules
[`Fermion/Fock.lean`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/Fock.lean),
[`Fermion/FermionFactor.lean`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionFactor.lean).

* [Arithmetic.FermionBasis](../src/Arithmetic/FermionBasis.agda) enumerates the exterior grade k of n
  modes bijectively by `Fin (choose n k)` (`decode`, `weight`, `complete`, `unique`), via
  `Probability.FixedWeight.choose≡C`.
* [Arithmetic.FermionOperators](../src/Arithmetic/FermionOperators.agda) defines signed creation/annihilation
  `act` over an arbitrary commutative ring (including characteristic two) and proves the canonical
  anticommutation relations: `mixed` ({a,a†} = δ), `same` (two equal operators anticommute to zero) and
  `square-zero` (nilpotence), the constructive counterparts of `Fock.creation_mul_creation`,
  `annihilation_mul_annihilation` and `annihilation_mul_creation`.
* [Arithmetic.FermionTransition](../src/Arithmetic/FermionTransition.agda) and
  [Arithmetic.FermionResolution](../src/Arithmetic/FermionResolution.agda) track the grade and signed
  coefficient of each nonblocked transition and resolve a two-step transition through the exact
  intermediate exterior grade (`Matrix.Base.delta-left`).
* [Arithmetic.FermionCrossing](../src/Arithmetic/FermionCrossing.agda) factors the two-wire crossing tensor
  of sizes n and C(n,k) through the adjacent exterior powers C(n,k+1) and C(n,pred k), as an instance of
  `Arithmetic.Crossing.Works`, over every commutative ring. This is a factorization size, not a rank-minimality
  claim.
* [Arithmetic.FermionChannels](../src/Arithmetic/FermionChannels.agda) assembles two transverse channels
  (`Assembly.coefficient`) by right label and multiplier index, the semiring-sum and tag-selection part of
  `FermionFactor.split_entry`.
* [Arithmetic.FermionExample](../src/Arithmetic/FermionExample.agda) checks signed cancellation through the
  vacuum and top exterior grade over ℤ, by computation.
* [Arithmetic.FermionEnergy](../src/Arithmetic/FermionEnergy.agda) defines the doubled mode energy
  `energy` (mode i contributes 2i+1) and the combinatorial single-mode toggle `Toggle`, and proves
  `change`/`change-delete`: creating (resp. deleting) mode i changes the energy by exactly 2i+1. This is
  the constructive counterpart of
  [`Fermion.mode_lt_weight`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/Fermion.lean),
  stated for the exact successor state. `reflects` shows that `Toggle` is exactly the state-level content
  of a nonblocked `act` for every commutative ring, since `FermionTransition.Column`'s degree-only index
  cannot determine the energy change. `enumerate`/`sound`/`complete` list every state of a fixed mode
  count (`State n`) of energy at most a given budget, the constructive counterpart of `Fermion.states` for
  an ambient mode count rather than all of ℕ.
* [Arithmetic.FermionPascal](../src/Arithmetic/FermionPascal.agda) gives an explicit integral left inverse
  of the fermion pairing on the d-fermion states of energy ≤ H, for all n, d, H (`inverse`, `pairing⁻¹`).
  The pairing is the signed Gram kernel of the compound C_d(L) of the Pascal matrix (`binomial-gram`,
  Vandermonde; `gram-minor`, `Matrix.Compound.minor-product`). C_d(L⁻¹) inverts C_d(L), and both vanish
  when the column state has larger energy, so the inverse relations restrict to every energy downset
  ([Arithmetic.CompoundTriangular](../src/Arithmetic/CompoundTriangular.agda) `minor-lower`,
  `Downset.Gram.left-inverse`, over any commutative ring). Constructive counterpart, with an explicit
  inverse, of [`PascalInverse.pairing_left_inverse`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/PascalInverse.lean);
  [Arithmetic.FermionPascalExample](../src/Arithmetic/FermionPascalExample.agda) evaluates n = 3, d = 2.
* [Arithmetic.FermionKernel](../src/Arithmetic/FermionKernel.agda) gives the coefficient sequences `F k`
  and `R k` of (1 - X)^(-k) at zero and at infinity over ℤ. Both are lowered by the backward difference
  (`difference` by Pascal's rule, `reflected-difference` by s ↦ -s - k); hence `partial-cancellation`
  (Δ^L F k = Δ^L R k for k ≤ L) and `full-delta` (Δ^L F (L+1) - Δ^L R (L+1) = 1), the constructive
  counterparts of [`WickKernel.kernel_partial_cancellation` and `kernel_full_delta`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickKernel.lean).
  [Arithmetic.FermionKernelExample](../src/Arithmetic/FermionKernelExample.agda) evaluates them at sample degrees.
* [Arithmetic.FermionScalar](../src/Arithmetic/FermionScalar.agda) `differentiated-kernel`: over ℤ, for all
  natural r, i, j, (-1)^i C(r+i, i) C(r, j) = (-1)^i C(i+j, i) F (i+j+1) (r - j), with integer subtraction.
  For j ≤ r this is `Probability.SliceMoments.choose-incidence` at n = r+i, w = i+j, k = i; for j > r both
  sides vanish. Constructive counterpart of [`WickKernel.differentiated_kernel`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickKernel.lean);
  [Arithmetic.FermionScalarExample](../src/Arithmetic/FermionScalarExample.agda) evaluates (3, 1, 2) and (1, 1, 2).

* [Arithmetic.FermionShiftBounds](../src/Arithmetic/FermionShiftBounds.agda) bounds the doubled energy of
  the intermediate state over ℤ, for e ≤ E and u, v ≤ H: `forward-bound` (e + v + 2(s − a) ≤ E + H + 2s)
  and `reverse-bound-sharp` (e + u + 2(−s − 1 − L + a) + 2 ≤ E + H − 2s for a ≤ L), with `reverse-bound`
  dropping the 2. `forward-empty`, `reverse-empty` and `reverse-empty-sharp` exclude every natural weight
  when the cutoff is negative (for the sharp reverse form, below 2). These are the energy estimates inside
  [`FermionCutoff.coefficientIdentity_of_truncated`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionCutoff.lean).
  [Arithmetic.FermionShiftBoundsExample](../src/Arithmetic/FermionShiftBoundsExample.agda) checks
  E = 0, H = 1, s = 1, where the reverse cutoff is −1.
* [Arithmetic.FermionPadding](../src/Arithmetic/FermionPadding.agda) `padding`: over ℤ, for L ≤ H and every
  f : ℕ → ℤ, Σ_{a ≤ H} (-1)^a C(L, a) f a = Σ_{a ≤ L} (-1)^a C(L, a) f a, as `Matrix.Base.sum` over Fin (H+1)
  and Fin (L+1). The extra terms vanish by `Probability.FixedWeight.choose-above` and are dropped by
  `Polynomial.BoundedSum.sumN-ext` through `Finite.BoundedSumFin.sumN-fin`. This is the range-padding step of
  [`WickMultiplier.iterate_kernelDifference_eq_fin_sum`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickMultiplier.lean);
  the finite-difference expansion is not formalized.
  [Arithmetic.FermionPaddingExample](../src/Arithmetic/FermionPaddingExample.agda) evaluates f a = a² at
  L = 0 (value 0) and L = 2, H = 4 (value 2), and shows that H = 1 < L = 2 gives −2.
* [Arithmetic.FermionLabel](../src/Arithmetic/FermionLabel.agda) relates the two state descriptions.
  `occupied` lists the occupied modes of a state of degree d in increasing order and `occupation` sets
  the bits of a word; `fixed↔increasing` proves them inverse between states of degree d and increasing
  words of length d, and with `FermionBasis.complete`/`unique`, `basis↔increasing` gives
  `Fin (choose n d)` ↔ increasing words. `energy-occupied` and `energy-occupation` identify
  `FermionEnergy.energy` with `FermionPascal.energy`, and `bounded↔label` restricts the bijection to
  `Bounded H` states and `Label H` words. Constructive counterpart of Mathlib's
  [`Finset.orderEmbOfFin`](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/Data/Finset/Sort.lean)
  and of `weight_enumeration` in
  [`PascalTriangular.lean`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/PascalTriangular.lean);
  [Arithmetic.FermionLabelExample](../src/Arithmetic/FermionLabelExample.agda) evaluates four modes.
* [Arithmetic.FermionPoleBudget](../src/Arithmetic/FermionPoleBudget.agda) decides which kernel law
  applies to a cleared matching. From w = 2(L+1) and 2p + r = w (w = u + v the doubled energy of both
  words, p the pole order, r the residual doubled energy): `full-order` (r = 0 ⇒ p = L+1) and
  `partial-order` (r > 0 ⇒ p ≤ L), the arithmetic cores of
  [`Matching.poleOrder_eq_of_residual_nil` and `poleOrder_le_of_residual_ne_nil`](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickPoles.lean).
  Applied to `FermionKernel.full-delta` and `partial-cancellation`, `cleared-coefficient` gives
  Δ^L F p s − Δ^L R p s = 1 if r = 0 and 0 otherwise, at every integer s. The equation 2p + r = w
  (`Matching.twice_poleOrder_add_residual`) is a hypothesis.
  [Arithmetic.FermionPoleBudgetExample](../src/Arithmetic/FermionPoleBudgetExample.agda) checks L = 2 with
  (p, r) = (3, 0) and (2, 2).

**Remaining gaps.** The paper's shifted identity (4.1) and its Theorem 4.1, and the resulting
asymptotic bounds, are not formalized; equation (3.2) alone gives no shifted rates. The inverse
pairing is proved only per cardinality d, as a kernel on increasing words with an energy-truncated
sum, not yet as a block-assembled `Fin`-enumerated matrix. `FermionLabel.basis↔increasing` indexes
the words by `Fin (choose n d)`, but `Matrix.Compound.Σinc` has not been reindexed as a sum over
`Fin (choose n d)`. `FermionChannels` composes to a cubic coordinate overhead without
yet building the shifted coefficient matrices or their support.

## Matrix rank as a cut spectral point

Source: [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf),
§2.1 (flattening rank as a spectral point) and Lemma 2.2; V. Strassen, *The asymptotic spectrum of tensors*,
J. Reine Angew. Math. 384 (1988), [doi:10.1515/crll.1988.384.102](https://doi.org/10.1515/crll.1988.384.102).

* [Tensor.CutSpectrum](../src/Tensor/CutSpectrum.agda), over a finite field: `mono` (rank (L·A·R) ≤ rank A, composing
  `KroneckerRank.rank-productˡ` and `ImageCount.Product.rank-productʳ`), `rank-diag` (rank of a block diagonal is the
  sum, from the rank factorizations and one-sided inverses of `RowBasis.Factorization`), `diag-mono` and `⊗-mono`
  (⊕ and ⊗ preserve restriction), and the matrix converse `from-rank` (rank A ≤ rank B implies A ≼ B). With
  `KroneckerRank.kronecker-rank`, `rank-power` gives rank (A^⊗k) = (rank A)^k and `power-obstruction`: if
  rank Y < rank X, no positive Kronecker power of X restricts to that power of Y.
* [Tensor.CutSpectrumExample](../src/Tensor/CutSpectrumExample.agda) computes over 𝔽₂ the flattening ranks (1,3) of
  the wire Δ_BC(3) and (2,2) of Δ_AB(2) across the A and B cuts. The A flattenings restrict at every power; the B
  flattenings obstruct at every positive power.

**Remaining gaps.** That a tensor flattening sends restriction, ⊕ and ⊗ to matrix restriction, `diag` and the
Kronecker product up to row and column permutations is not proved, so the example is a statement about flattenings,
not yet about tensor restriction.

## Planar tensor geometry: finite route lemmas (Eto)

Source: Tokuhiro Eto, *The Integers We Thought We Knew*, [arXiv:2612.04265v1](https://hexagonmath.org/pdf/2612.04265v1).
These are the finite lemmas behind the direct planar proof route in the README. Many of those
lemmas are proved. Theorems 3.4, 3.5, 7.8 and A.11 are not assembled, and the limiting and
real-analytic arguments remain open. Sources for the open obligations are collected at the end
of the polynomial-charge section. All entries are over ℤ or ℚ unless stated otherwise.

* [Arithmetic.CopyRestriction](../src/Arithmetic/CopyRestriction.agda) (Eto E1, E2): `copy-restricts`
  synchronizes `m` direct copies of a tensor on a nonempty leg list, via `⟨ m ⟩⊗_` and `Family`/`stack`;
  `absorb`/`absorb-restricts` prove scalar absorption on one leg.
  [Arithmetic.CopyRestrictionExample](../src/Arithmetic/CopyRestrictionExample.agda) checks both.
* [Arithmetic.LevelRestriction](../src/Arithmetic/LevelRestriction.agda), [Arithmetic.LevelPower](../src/Arithmetic/LevelPower.agda),
  [Arithmetic.UnitPowers](../src/Arithmetic/UnitPowers.agda), [Arithmetic.RationalLevel](../src/Arithmetic/RationalLevel.agda)
  (Eto Lemma A.2): for integer weights on a subset of legs whose sum on the support lies in [0,D], select
  one level by evaluating at D+1 nonzero rational nodes, charging only the participating legs.
* [Arithmetic.Bini](../src/Arithmetic/Bini.agda), [Arithmetic.BiniCoefficient](../src/Arithmetic/BiniCoefficient.agda),
  [Arithmetic.BiniPower](../src/Arithmetic/BiniPower.agda), [Arithmetic.RationalBini](../src/Arithmetic/RationalBini.agda),
  [Arithmetic.RestrictionPower](../src/Arithmetic/RestrictionPower.agda): general constructive Bini interpolation,
  proving the kD+1-copy restriction for arbitrary polynomial local maps with automatic construction of rational
  interpolation nodes; extracts the leading coefficient of the nth power of a polynomial degeneration of residual
  degree D from nD+1 copies.
* [Arithmetic.MapCoefficient](../src/Arithmetic/MapCoefficient.agda) and
  [Arithmetic.MapDegeneration](../src/Arithmetic/MapDegeneration.agda) give division-free extraction for
  polynomial local maps on an arbitrary source tensor. For m ≥ 1 legs, `bounded` extracts coefficient h
  from (1+h)^(m−1) shared copies. The first exponent is either zero or positive. In the first case,
  remove a leg from the recursion. In the second, drop its constant coefficient and decrement h.
  If lower coefficients vanish, `Powers.restrict` obtains the kth power of the target from
  (1+kh)^(m−1) copies of the kth power of the source. These proofs use commutative semirings with
  `Tensor.Coefficients.Laws` and, for powers, a constant embedding preserving one and multiplication.
  [ListMapDegeneration](../src/Arithmetic/ListMapDegeneration.agda) instantiates the laws over a
  commutative ring. [Integer examples](../src/Arithmetic/ListMapDegenerationExample.agda) include
  the linear coefficient of 3(1+X)².
* [Arithmetic.DegenerationPrice](../src/Arithmetic/DegenerationPrice.agda) proves
  `Monotone.degeneration` under normalized price laws, Archimedean comparison and positive-power
  order reflection, without the sum law ([Eto, Theorem 3.5(a)](https://hexagonmath.org/pdf/2612.04265v1#page=10)).
* [Arithmetic.CopyWitness](../src/Arithmetic/CopyWitness.agda), [Arithmetic.CopyWeights](../src/Arithmetic/CopyWeights.agda),
  [Arithmetic.CopyStages](../src/Arithmetic/CopyStages.agda), [Arithmetic.CopyBounds](../src/Arithmetic/CopyBounds.agda)
  (Eto A.2/A.3): the three-stage constructive copying restriction with exact output support and explicit
  overhead bounds. [Arithmetic.CopyWitnessExample](../src/Arithmetic/CopyWitnessExample.agda) checks copying
  and rejection on a binary alphabet.
* [Arithmetic.CopyPrice](../src/Arithmetic/CopyPrice.agda), [Arithmetic.LinearOverhead](../src/Arithmetic/LinearOverhead.agda)
  (Eto A.3): `δ(J∪{z}) + δ(I) ≤ δ(J) + δ(I∪{z})` for `I ⊆ J`, proved constructively under explicit price and
  order assumptions, eliminating the paper's two limiting arguments via Archimedean comparison and binary
  alphabets (no logarithms or real analysis). [Arithmetic.LinearOverheadExample](../src/Arithmetic/LinearOverheadExample.agda)
  checks the bound numerically. The remaining dependency is establishing the price assumptions for a concrete
  spectral model.
* [Arithmetic.CopySubmodular](../src/Arithmetic/CopySubmodular.agda) (Eto Corollary A.4(a)): given the copying
  inequality `Copying δ` (a hypothesis, since its own proof in Eto ends with a limit `q → ∞`) for `I ⊆ J` and a
  new site, telescopes along a duplicate-free list of new sites to prove submodularity
  `δ(zs++A) + δ C ≤ δ A + δ(zs++C)` for `C ⊆ A` nonempty. No modular valuation assumption; δ need not be
  permutation-invariant.
* [Arithmetic.Intersecting](../src/Arithmetic/Intersecting.agda) (Eto A.4(a)): `δ(A∪B) + δ(A∩B) ≤ δ(A) + δ(B)`
  for finite subsets with nonempty intersection, by finite-set induction deriving cancellation from the A.3
  Archimedean price assumptions and nonnegative prices.
  [Arithmetic.IntersectingExample](../src/Arithmetic/IntersectingExample.agda) includes a counterexample showing
  the nonempty-intersection hypothesis is necessary.
* [Arithmetic.PathHull](../src/Arithmetic/PathHull.agda) (Eto A.4(b,c)): a path-length bound allowing repeated
  sites, collinear diameter equality given extreme endpoints, and convex-hull invariance given finite segment
  certificates, reusing `Intersecting`'s submodularity (avoiding EPR contraction and sorting).
  [Arithmetic.PathHullExample](../src/Arithmetic/PathHullExample.agda) is a five-site example with an auxiliary
  construction point. Remaining bridge: constructing segment certificates from Euclidean convex combinations.
* [Arithmetic.DegreeBracket](../src/Arithmetic/DegreeBracket.agda) (Eto A.13): `degree-bracket`/`binomial-bracket`
  bracket a rational target `t` between adjacent binomial-ratio degrees `ρ(ℓ) = (Q−ℓ)/(ℓ+1)` within a factor-4
  slack, via the `Bracket` record (`k`, `j`, `split`, `below`, `above`).
  [Arithmetic.DegreeBracketExample](../src/Arithmetic/DegreeBracketExample.agda) instantiates `Q = 2`.
* [Arithmetic.DegreeInterior](../src/Arithmetic/DegreeInterior.agda): extracts `0 < ℓ < Q` from `Bracket.split`
  and instantiates both `FermionSplitWitness.nonzero` and `DegreeBracket.binomial-bracket` at the same `ℓ`
  (`interior-witnesses`). [Arithmetic.DegreeInteriorExample](../src/Arithmetic/DegreeInteriorExample.agda) checks `Q = 2`.
* [Arithmetic.DegreeSlack](../src/Arithmetic/DegreeSlack.agda): cross-multiplies a rational-approximation slack
  hypothesis `t/2 ≤ s ≤ 2t` (`Slack`, over ℕ by cross-multiplication) into `DegreeBracket`'s four binomial
  inequalities, giving two-sided factor-8 bounds relating `R₊/R` and `R/R₋` to `s` and `1/s` (`SlackBracket`,
  `slack-bracket`). Transfer lemma, not independently attributed to Eto.
  [Arithmetic.DegreeSlackExample](../src/Arithmetic/DegreeSlackExample.agda) instantiates `t = 3`, `s = 10/3`.
* [Arithmetic.CornerHalving](../src/Arithmetic/CornerHalving.agda) (Eto A.11): over ℚ, clears denominators in the
  identity `(1/2−t)(p00+p11) + t(p01+p10) − tΓ/2 = (p00+p11)/2 + tΓ/2` where `Γ = p01+p10−p00−p11` (`corner-halving`,
  `corner-halving-Γ`), proved via `Data.Rational.Tactic.RingSolver`; no sign premise on Γ.
  [Arithmetic.CornerHalvingExample](../src/Arithmetic/CornerHalvingExample.agda) checks a numeric instance.
* [Arithmetic.SplitCost](../src/Arithmetic/SplitCost.agda) (Eto Lemma A.14(iii)): for a point splitting a segment
  of length `d` into `a+b=d`, a route with unit cost `L` on one part and `L₊` on the other costs exactly
  `d·L + b·(L₊−L)`; the mirrored route costs `d·L + a·(L₋−L)` (`upper-route-shift`, `lower-route-shift`, and the
  bound forms `upper-split-bound`/`lower-split-bound` with their endpoint specializations). Covers both endpoints;
  over ℤ since the lower shift can be negative; no nonnegativity premise needed beyond `a+b=d`.
  [Arithmetic.SplitCostExample](../src/Arithmetic/SplitCostExample.agda) checks `d=5, a=2, b=3, L=4, L₊=6, L₋=1`.
* [Arithmetic.SplitMidpointCost](../src/Arithmetic/SplitMidpointCost.agda) (Eto Lemma A.14): combines the four
  corner costs, each with its own absolute error, by `max` with one shared binary penalty `κ`
  (`split-midpoint-cost`, `max4`, `max4-lub`): the combined cost minus the base wire cost `D` is bounded by
  max shift + max error + κ. No sign assumptions on the corners.
* [Arithmetic.WireMove](../src/Arithmetic/WireMove.agda) (Eto Lemma A.1(c)): moving one tensor leg through an
  identity wire as a `Tensor.Restriction.Restricts` witness (`wire-move`), with the old leg and near wire end
  grouped and the far end untouched; `wire-move-tensor` lifts this through any number of extra legs via
  `CrossingRoute.slices`/`lift-maps`. Distinct from `Arithmetic.WireRewrite` (rewrite certificates with substitution).
* [Arithmetic.MidpointGrid](../src/Arithmetic/MidpointGrid.agda): for an integer-valued dyadic grid function
  satisfying a common-grid consistency equation and midpoint convexity, `chord-bound` proves the cleared chord
  bound `2^n·f(k/2^n) ≤ (2^n−k)·f(0) + k·f(1)` for all `k ≤ 2^n`, by induction on `n` via an even/odd view of
  the index. No real limits. Not yet connected to a tensor-placement application.
* [Arithmetic.BalancedSumPrice](../src/Arithmetic/BalancedSumPrice.agda): under an ordered additive-group price
  bound `F(x+y) ≤ (F x ⊔ F y) + c` for nonzero `x, y, x+y` (`c ≥ 0`), `balanced-price` proves a depth-`d` binary
  sum tree (`Tree V d`, depth-indexed so deeper trees are unrepresentable) of at most `2^d` leaves, each of price
  `≤ b`, costs at most `b + d·c` when the total is nonzero. Zero subtrees handled by decidable-zero case split.
* [Arithmetic.TriangleWireMap](../src/Arithmetic/TriangleWireMap.agda) (Eto Lemma A.5): turns `TriangleSupport`
  survivors into the coefficient identity for three local filters on triangle wires (`survivor⇔coeff`, assuming
  `ProgressionFree B`); each corner's pair of labels determines the underlying `(i,u)`
  (`wire-a/b/c-injective`, no assumption on `B`), and `wires-bounded` gives the range assumption. No density
  estimate (Behrend's bound on `|B|` is not formalized).
* [Arithmetic.SquareFilterPair](../src/Arithmetic/SquareFilterPair.agda) (Eto 7.8): multiplies two
  `Filter.At.filtered-sum` results (`paired`, `paired-survives`, `paired-vanishes-left/right`): one exactly on
  both matching equations, zero on failure of either.
* [Arithmetic.SquareCutoffReverse](../src/Arithmetic/SquareCutoffReverse.agda): the converse of
  `SquareFilterExponent.cutoff-attained` on the diagonal with all labels `≤ n`, and the full iff
  `cutoff-attained⇔` including `n = 0`.
* [Arithmetic.SquareWeights](../src/Arithmetic/SquareWeights.agda): over a commutative ring with supplied
  entrywise inverses, `Weight` record with `cancel`/`cancel′` proving cancellation on matching labels, `_⊗w_`
  and `kronWeight` for legwise products of weight matrices inheriting these inverses under `combine`. No matrix
  inverse.
* [Arithmetic.SquareWireProjection](../src/Arithmetic/SquareWireProjection.agda) (Eto §7): the centre node on four
  size-L wire ends, `centre a b c d = I a c * I b d`, joining opposite ends; `centre-contractˡ` proves
  contracting one pair of ends against any two-label tensor returns that tensor at the other pair, so with
  identities on all four ends the full contraction leaves only `I i k * I j l` (`centre-four-identities`).
  Parameterised over a `Semiring`.
* [Arithmetic.SquareStar](../src/Arithmetic/SquareStar.agda) (Eto §7.1, Theorem 7.8): the centre coefficient map
  `centre C i i' j j' = I i i' * (I j j' * C i j)` realizing `T_C`; `star-collapse` shows the star of any 4-index
  tensor collapses to that tensor via four `delta-left` uses, and `star-sum` proves the four-delta sum equals
  the weighted opposite-pair diagonal `I xa xa' * (I xb xb' * C xa xb)`, with no sign or nonvanishing premise on
  `C` (zero weights covered; Eto's nonzero hypothesis is needed only later, for cancellation against `C⁻¹`).
  [Arithmetic.SquareStarExample](../src/Arithmetic/SquareStarExample.agda) checks zero-weight, diagonal and
  off-diagonal cases.
* [Arithmetic.SquareWireSupply](../src/Arithmetic/SquareWireSupply.agda) (Eto 7.8, "the source"): tensors the
  centre selector (`SquareWireProjection.centre`) with the spectator weight `T_C` (`SquareStar.centre`) at a
  fifth site O, and proves the restriction to fixed labels at O supplies Eto's synchronized tensor S (`supply`),
  by two applications of `centre-contractˡ`. Holds over any `Semiring` and allows zero entries of C.
* [Arithmetic.SquareLeadingTerm](../src/Arithmetic/SquareLeadingTerm.agda) (Eto 7.8): for the filtered double sum
  over `g, g'`, `below-vanishes` proves all coefficients below degree `6n²` vanish (via
  `SquareFilterPair.paired-vanishes-left/right` and `SquareFilterExponent.cutoff-bound`), and `leading` proves
  the coefficient at exactly `6n²` equals the two output deltas `δ v1 v2 · δ u1 u2` (via `cutoff-attained`,
  `SquareCutoffReverse`'s converse and `SquareWeights.cancel`, isolating the single surviving `(h,k)` pair).
  New reusable finite-sum lemmas `sum<-zero`, `sum<-single`.
* [Arithmetic.SquareCost](../src/Arithmetic/SquareCost.agda): `subtract-three-≤ : 4·q^m − 3 ≤ 4·q^m`;
  `square-cost-cleared`: `1 ≤ q`, `q^(8m) ≤ C^m·(4q^m−3)^4` implies `q^(4m) ≤ 4^4·C^m`, proved by positive
  cancellation after writing `x = q^(4m)` and using monotonicity of `(4q^m−3) ≤ 4q^m` under `^4`.
* [Arithmetic.WordMismatch](../src/Arithmetic/WordMismatch.agda): distinct fermionic occupation words
  (`State n = Vec Bool n`) disagree at some mode (`mismatch`, by induction), and distinct fixed-degree
  `FermionBasis` labels decode to disagreeing words (`labelMismatch`), reusing `FermionBasis.unique`'s
  injectivity of `decode`.
* [Arithmetic.WordCoordinates](../src/Arithmetic/WordCoordinates.agda): for a fixed binary word `w`, `split`
  separates a vector into its true-letter and false-letter entries (order preserved), `merge` interleaves them
  back, and `merge-split`/`split-merge` prove the two maps are mutual inverses — so `Vec A n ≃ Vec A (ones w) × Vec A (zeros w)`.
* [Arithmetic.DirectEntry](../src/Arithmetic/DirectEntry.agda): computes `Tensor.Legwise.Ops.direct`'s entries on
  all-left (`direct-inl`), all-right (`direct-inr`) and mixed (`direct-mixed`, via `HasLeft`/`HasRight`) leg
  choices, assuming a nonempty leg list for the homogeneous cases.
* [Arithmetic.WordTagDelta](../src/Arithmetic/WordTagDelta.agda): in a power of a direct sum, tags from distinct
  words at two legs force a zero entry (`tagged-zero`), via `WordMismatch.mismatch` locating a differing factor
  and `DirectEntry.direct-mixed`. Cites the 2^k block structure of powers of direct sums from
  Christandl–Vrana–Zuiddam, *Barriers for fast matrix multiplication from irreversibility*, JAMS 2023, §2.
* [Arithmetic.WordShuffleProduct](../src/Arithmetic/WordShuffleProduct.agda): with a common tag `w` on all legs,
  `shuffle-entry` shows a word-tagged entry of `power (direct T U) n` equals the reordered product of the two
  tensor powers' entries, via `WordCoordinates.merge` and `DirectEntry.direct-inl/direct-inr`; covers `k = 0, n`.
  Adds `ones-equiv-degree : ones w ≡ FermionBasis.degree w` connecting `WordCoordinates` to `FermionBasis`.
* [Arithmetic.SignEntry](../src/Arithmetic/SignEntry.agda) (Eto Theorem 4.3, step E3): every entry of an integer
  `Tensor.Finite.act` whose matrices have entries of absolute value `≤ 1` is bounded by the input's entrywise ℓ₁
  norm `abs-sum` (`sign-entry`), by induction on legs using the triangle inequality and `|a·b| ≤ |b|` when
  `|a| ≤ 1`, reusing `HeightCalculus`'s `Bound`/`bound-+`/`bound-*`. `abs-sum` is the shared recursive
  entrywise-absolute-sum definition reused by `SignNormPower` and `SignTail`.
* [Arithmetic.SignNormPower](../src/Arithmetic/SignNormPower.agda): `abs-sum` is multiplicative under legwise
  Kronecker products and powers (`abs-sum-kron`, `abs-sum-power`), with `abs-sum-unit` for the degree-0 case, via
  `Matrix.Kronecker.sum-combine` and `remQuot-combine` at the ℕ semiring.
* [Arithmetic.SignedDigits](../src/Arithmetic/SignedDigits.agda) (Eto Theorem 4.3, step E4): every integer with
  absolute value below `2^k` is its own sign times a k-digit binary number (`signed-digits`), with digits
  computed explicitly (`bits`, `value`, `bits-value`) via repeated division by 2; handles `k = 0` (forces `z = 0`)
  and negative `z` (common sign = `sign z`).
* [Arithmetic.SignTermCount](../src/Arithmetic/SignTermCount.agda) (Eto §4.3): a generic bijection between a
  dependent tuple of `Fin` bounds and `Fin (product of the bounds)` (`encode`/`decode`, `encode-injective`), by
  iterating the standard library's `combine`/`remQuot` bijection, specialised to `m :: cn :: replicate d (2Kn+1)`
  to give an exact count of terms after expanding `m` copies, `cn` multiplier bits and `d` local maps with
  exponents in `[−Kn,Kn]` (`encodeTerm-injective`), not merely an injection-based upper bound.
* [Arithmetic.SignTail](../src/Arithmetic/SignTail.agda) (Eto Theorem 4.3(a), estimate via E3 for high-height
  terms): bounds the discarded terms with height `h_j ≥ L` by `J·‖T‖₁^n / 2^L` under sign restriction, stated as
  the integer inequality after clearing denominators by `2^(L+D)` (`sign-tail`); combines `SignEntry`'s triangle
  inequality and `sign-entry` bound with `SignNormPower.abs-sum-power`.
* [Arithmetic.MinorCongruence](../src/Arithmetic/MinorCongruence.agda) proves Eto Proposition 5.1(a).
  If integer matrices X and B agree modulo d and B has rational rank r, `minor-divisor` proves that
  d^max(k−r,0) divides every k × k minor of X. `index-divisor` gives the Smith index consequence.
* [Arithmetic.MinorPrimePower](../src/Arithmetic/MinorPrimePower.agda): converts `MinorCongruence.index-divisor`
  into prime-power ℕ divisibility (`modulus-divisor`, `power-divisor`, `valuation-bound`, `Approximant`,
  `approximant-budget`); adds `Arithmetic.PrimeBudget.combine-listed`.
* [Matrix.KroneckerMinor](../src/Matrix/KroneckerMinor.agda): `minor-⊗`, selecting product coordinates commutes
  with Kronecker products, and `det-minor-⊗`; a port of Mathlib's
  [`Matrix.kroneckerMap_submatrix_submatrix`](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Data/Matrix/Kronecker.html).
* [Matrix.KroneckerDeterminantPower](../src/Matrix/KroneckerDeterminantPower.agda): `det-power`:
  `det (power k A) ≈ det A ^ exponent m k` where `exponent m k = k · m^(k∸1)`.
* [Arithmetic.CRTPriceBound](../src/Arithmetic/CRTPriceBound.agda) (Eto Lemma 6.3): `chinese-remainder-step`, the
  Chinese remainder combination step, under `Multipliers` and `Subadditive` price hypotheses; `step-price`
  bounds `R(crt e Y) ≤ n·B` for prime count `n`.
* [Arithmetic.CRTLoss](../src/Arithmetic/CRTLoss.agda): explicit constructive thresholds at which the prime-count
  multiplier `P` from `CRTPriceBound` is absorbed into a small increase of an exponential growth rate, for
  natural gaps `g` (`prime-count-threshold`, `absorb`, threshold `m₀ = P`) and rational gaps `a/b` cleared of
  denominators (`prime-count-threshold-rational`, `absorb-rational`, threshold `m₀ = P^b`); `n≤2^n` underlies both.
* [Arithmetic.SmithComparison](../src/Arithmetic/SmithComparison.agda), [Arithmetic.SmithPowerBudget](../src/Arithmetic/SmithPowerBudget.agda):
  strengthened multi-prime Smith comparison, proved by integral compression, avoiding separate
  valuation-minimizing minor searches at each prime.
* [Arithmetic.FermionSplit](../src/Arithmetic/FermionSplit.agda), [Arithmetic.FermionSplitWitness](../src/Arithmetic/FermionSplitWitness.agda),
  [Arithmetic.CrossingRoute](../src/Arithmetic/CrossingRoute.agda), [Arithmetic.CrossingSlice](../src/Arithmetic/CrossingSlice.agda)
  (Eto A.11): fermionic splitting of a tensor slice by creation and annihilation, the two terms adding
  entrywise to the slice times an identity matrix; grouped local maps at endpoints and interior points while
  fixing all spectator legs. [Arithmetic.FermionSplitExample](../src/Arithmetic/FermionSplitExample.agda) checks
  both signs over the integers.
* [Arithmetic.FermionPrescribed](../src/Arithmetic/FermionPrescribed.agda): constructs a fixed-degree `State Q`
  with a prescribed occupied/vacant mode (`occupying`, `vacating`, and their necessity converses), with
  `toBasis`/`fromBasis`; feeds `FermionSplitWitness.nonzero` for degrees strictly between 0 and the number of
  modes.
* [Arithmetic.BinomialGrouping](../src/Arithmetic/BinomialGrouping.agda) (Eto Theorem 3.5): groups binary words by
  Hamming weight (`fixed-degree-sum`, `binomial-grouping`), realizing a sum of supplied local maps indexed by
  fixed-weight words using one copy per word; `fixed-degree-restricts` ties into `CopyRestriction`.
* [Arithmetic.GroupedWordProjection](../src/Arithmetic/GroupedWordProjection.agda) (Eto Theorem 3.5): the converse
  direction to `BinomialGrouping.fixed-degree-restricts`. `grouped-word-projection` assembles the restriction
  from `(S⊕T)^n` to `choose(n,k)` synchronized copies of `S^k⊗T^(n−k)` with explicit leg-local 0/1 projections
  (`Sel`, `emb`), via a general synchronized-copy criterion (`sync-restricts`): each copy label picks a
  degree-k word; matching labels reduce to the block entry by `WordShuffleProduct.shuffle-entry`, disagreeing
  labels give zero by `WordTagDelta.tagged-zero`. [Arithmetic.GroupedWordProjectionExample](../src/Arithmetic/GroupedWordProjectionExample.agda)
  checks `n = 2, k = 1` over ℕ.

## Planar assembly: transport, cuts, Eto 7.8 monomials and A.11(b)/(c)

Source: Tokuhiro Eto, *The Integers We Thought We Knew*, [arXiv:2612.04265v1](https://hexagonmath.org/pdf/2612.04265v1).
Continues the previous section with the tasks of `~/agda_research/PLANAR-ASSEMBLY-QUEUE.md`. All entries
are over ℕ, ℤ or ℚ unless stated otherwise.

* [Arithmetic.ConvexSites](../src/Arithmetic/ConvexSites.agda), [Arithmetic.ConvexSplit](../src/Arithmetic/ConvexSplit.agda),
  [Arithmetic.ConvexCertificate](../src/Arithmetic/ConvexCertificate.agda) (Eto A.1–A.4): builds the segment
  certificates `PathHull` needs from convex combinations on the rational plane. `ConvexSplit.split` produces
  mix weights `u, v` with `u + v = 1` from two positive masses; `Blend.mix` is the resulting convex combination.
  [Arithmetic.ConvexSitesExample](../src/Arithmetic/ConvexSitesExample.agda) checks an interior triangle point
  with a zero-mass suffix.
* [Arithmetic.MaskPrefix](../src/Arithmetic/MaskPrefix.agda) (Eto §3, A.1(a)): prepends `k` fresh outside sites
  to a `Data.Fin.Subset.Subset` (`prefix = replicate k outside ++ A`), matching `ConvexSites`' growing-prefix
  convention. `reflect-∈`/`reflect-∈⁻¹` give membership reflection at shifted indices via `Fin.raise`; `locate`
  shows membership in `prefix k A` can only come from a shifted original index, driving inclusion, intersection,
  union, singleton and inhabitedness transfer across the construction (`⊆-prefix`, `prefix-∩`, `prefix-∪`,
  `prefix-⁅⁆`, `Nonempty-prefix`).
* [Arithmetic.UnitPrefix](../src/Arithmetic/UnitPrefix.agda), [Arithmetic.UnitMapPrefix](../src/Arithmetic/UnitMapPrefix.agda)
  (Eto A.1(a)): `UnitPrefix` extends a `Tensor.Finite` shape by `k` fresh singleton legs
  (`unitPrefix = replicate k 1 ++ ds`), with `insert`/`drop` mutually inverse index maps (via `Fin 1`'s η-rule)
  and `extend` (pullback along `drop`) preserving/reflecting nonzero entries (`extend-preserves-nonzero`,
  `extend-reflects-nonzero`). `UnitMapPrefix.unitMaps` prepends identity matrices on those legs; `act-unitMaps-extend`
  shows the extended action agrees pointwise with extending the original action (reducing to `Tensor.Finite`'s
  `delta-left`), and `extend-restricts` lifts `Tensor.Restriction.Restricts` along `extend`.
* [Arithmetic.TrianglePrice](../src/Arithmetic/TrianglePrice.agda), [Arithmetic.Paraboloid](../src/Arithmetic/Paraboloid.agda),
  [Arithmetic.TriangleSizes](../src/Arithmetic/TriangleSizes.agda), [Arithmetic.TriangleSelection](../src/Arithmetic/TriangleSelection.agda),
  [Arithmetic.TrianglePacking](../src/Arithmetic/TrianglePacking.agda), [Arithmetic.DigitConvexity](../src/Arithmetic/DigitConvexity.agda)
  (Eto Lemma A.5, triangle bound): a constructive triangle bound using progression-free sets, without invoking
  Behrend's density theorem or logarithmic limits. [Arithmetic.TriangleExample](../src/Arithmetic/TriangleExample.agda)
  checks a numeric instance. Un-privates `GroupedWordProjection`'s `I-diag`/`I-off` for reuse.
* [Arithmetic.CutMasks](../src/Arithmetic/CutMasks.agda) (Eto A.6–A.10, Lemma A.8 "Cuts"): the finite sign-based
  abstraction, stripped of geometry. `Sign` (⊕/0s/⊖) gives `H⁺ H⁻ Z₀ : Vec Sign n → Subset n`; `cover∪`/`cover∩`
  state the sign trichotomy. `cut-union` (`closedSide⁺ ∪ closedSide⁻ ≡ Z ∪ C`) and `cut-meet` (`meet ≡ zeroPart`)
  reduce to distributive-lattice algebra on `Data.Fin.Subset`. Assumes `Z`, `C` and the sign assignment share
  one fixed `Fin n`. [Arithmetic.CutMasksExample](../src/Arithmetic/CutMasksExample.agda) checks an instance.
* [Arithmetic.ProjectionBlend](../src/Arithmetic/ProjectionBlend.agda) (constructive counterpart of Eto Corollary
  A.4(c)): an `AffineForm` on `Point = ℚ × ℚ` commutes with `ConvexSplit.Blend.mix` (`commute`), and given bounds
  `lo, hi` common to both endpoints (no ordering between them assumed), the blended value stays in `[lo, hi]`
  (`lo-bound`, `hi-bound`, `between`).
* [Arithmetic.CutIntersection](../src/Arithmetic/CutIntersection.agda) (Eto A.6–A.10): for an affine rational
  form `f` with `f(p) > 0 > f(q)`, `ConvexSplit.split` on masses `a = -f(q)`, `b = f(p)` gives the unique segment
  parameter hitting zero: `on-line` proves `eval f (Blend.mix s p q) ≡ 0`, via `ProjectionBlend.commute`.
* [Arithmetic.CutCounts](../src/Arithmetic/CutCounts.agda) (Eto Lemma A.9 proof): `open-bound⁺`/`open-bound⁻`
  prove `suc ∣ side ∪ E ∣ ≤ ∣ Z ∣` for either open side of `Z` (built on `CutMasks`), given `Z`'s own zero part
  (`zeroOfZ = Z ∩ Z₀ ss`, not `CutMasks.zeroPart`, which also folds in a post-cut mask `C`) has at least 2 sites
  and the other open side is nonempty, via a 3-way partition of `Z` and a new disjoint-union cardinality lemma
  `∣∪∣-of-disjoint`. Matches the paper's actual use in Lemma A.9's proof (cutting along a line through two points
  of `Z`), not the separate Cuts theorem A.6(c). [Arithmetic.CutCountsExample](../src/Arithmetic/CutCountsExample.agda)
  checks a tight 5-site instance.
* [Arithmetic.BudgetOrder](../src/Arithmetic/BudgetOrder.agda), [Arithmetic.UniformDeficit](../src/Arithmetic/UniformDeficit.agda),
  [Arithmetic.BudgetDeficit](../src/Arithmetic/BudgetDeficit.agda), [Arithmetic.EnergyPowerBudget](../src/Arithmetic/EnergyPowerBudget.agda)
  (Eto Proposition 5.5): `budget e qs = ∏ base(q)^(e q)` (`Arithmetic.PrimeBudget`) is monotone under pointwise
  exponent bounds (`budget-mono-∣`/`budget-mono-≤`) and scales as `budget (e·t) qs ≡ (budget e qs)^t`
  (`budget-scale`). `uniform-deficit` proves `D·ρ ≤ h·R ⇒ (D−h)·R ≤ D·(R∸ρ)` from unconditional natural-number
  distributivity of truncated subtraction alone (`D > 0`, `h ≤ D` not needed), lifted over a listed prime family
  by `uniform-deficit-list`. `budget-deficit` combines these: `budget e qs ^ ((D−h)·R) ≤ budget (e·(R∸ρ)) qs ^ D`
  given the per-prime bound `D·ρ q ≤ h·R` for every `q`. `energy-power-budget` drops the leading rank factor of
  `SmithComparison.power-comparison` for `r ≥ 1, k ≥ 1`, giving `b·b ≤ ∣energy X∣^(k·R)` via
  `Matrix.KroneckerDeterminantPower`'s exponent arithmetic; no stronger factor survives (the dropped term is
  exactly 1 at `r = 1`). [Arithmetic.BudgetOrderExample](../src/Arithmetic/BudgetOrderExample.agda) and
  [Arithmetic.BudgetDeficitExample](../src/Arithmetic/BudgetDeficitExample.agda) check numeric instances.
* [Arithmetic.SquareLocalDegree](../src/Arithmetic/SquareLocalDegree.agda) (Eto Theorems 7.7–7.8): for `h, v ≤ n`,
  `local-degree-bound` proves `h² + 2hv ≤ 3n²`, so the truncated subtraction in `SquareFilterExponent`'s
  ε-exponent never truncates (`local-degree-clear`); `local-epsilon-bound`/`local-epsilon-pair-bound` give the
  coarse upper bounds `6n²` per diagonal and `12n²` for both diagonals combined, for every `h, v₁, v₂, g ≤ n`,
  including `n = 0`. [Arithmetic.SquareLocalDegreeExample](../src/Arithmetic/SquareLocalDegreeExample.agda) checks
  instances.
* [Arithmetic.SquareWireDelta](../src/Arithmetic/SquareWireDelta.agda) (Eto Theorems 7.7–7.8): the identity delta
  on the paired alphabet `Fin(q·q)` (via `Data.Fin.Base.combine`) factors into the two component deltas
  (`I-combine`), using `combine`'s injectivity in each argument; `centre-combine` applies this to
  `SquareWireProjection`'s four-wire centre, showing the trivial centre on `Q × Q` is the tensor of two opposite
  identity wires. `central01` shows delta entries (always `0#` or `1#`) commute with everything, needing no
  commutativity hypothesis on the ambient semiring.
* [Arithmetic.SquareNodeWeights](../src/Arithmetic/SquareNodeWeights.agda) (Eto Theorem 7.8): supplies the
  `L = 4n+1` rational nodes `1, …, 4n+1` and centre index `2n` that `SquareFilterPair`'s abstract Vandermonde
  filter needs, reusing `RationalBini`'s existing separated node lists directly. `Instance n` instantiates
  `SquareFilterPair.Pair.Both` on this concrete data; `paired-zero` and `square-exponent-zero` check the `n = 0`
  base case.
* [Arithmetic.SquareMonomials](../src/Arithmetic/SquareMonomials.agda) (Eto Theorem 7.8): isolates, at a fixed
  row `h` and single node/weight, the product of one summand of the a-leg map and one summand of the a′-leg map
  (`Diagonal.monomial`), showing it collapses to the `g = 0` monomial `ω · ℓ^P · ε^E` with `P`, `E` the exponents
  already bounded by `SquareLocalDegree`/`SquareFilterExponent`; `Diagonal′` reuses this verbatim for the second
  diagonal. [Arithmetic.SquareMonomialsExample](../src/Arithmetic/SquareMonomialsExample.agda) checks an instance.
  Summing over `v, g` and combining all five legs into the full polynomial action remains open.
* [Arithmetic.WordMass](../src/Arithmetic/WordMass.agda), [Arithmetic.LargestGroup](../src/Arithmetic/LargestGroup.agda)
  (Eto Theorem 3.5): `mass w ≈ x^(degree w) · y^(n∸degree w)` (`mass-eq`), and `degree-term` shows the degree-k
  group of word masses, summed via `BinomialGrouping.sumDegree`, equals the k-th binomial term of the standard
  library's `Algebra.Properties.CommutativeSemiring.Binomial.theorem`. `LargestGroup.binomial-bound` shows a
  common upper bound `U` on all `n+1` binomial summands gives `(x+y)^n ≲ (n+1)·U` over an abstract comparison
  relation; `MaxIndex.binomial-bound-max` gives the maximizing-index version from totality alone.
  [Arithmetic.WordMassExample](../src/Arithmetic/WordMassExample.agda) and
  [Arithmetic.LargestGroupExample](../src/Arithmetic/LargestGroupExample.agda) check instances.
* [Arithmetic.WordReassembly](../src/Arithmetic/WordReassembly.agda) (Eto Theorem 3.5, one-leg case): the
  converse of `GroupedWordProjection.grouped-word-projection`. `reassembly-sumWords` shows `power (direct Z S T) n x`
  equals `sumWords (pad n x)`, where `pad n x w` is `x`'s own block value when `w` is its own tag word and `0#`
  for every mixed word (`pad-own`, `pad-mixed`), using `WordShuffleProduct`'s shuffle/power entries and the
  join/merge tag-splitting lemmas; `reassembly` regroups this by degree via `BinomialGrouping`. Assumes exactly
  one leg on each side. Arbitrary positive arity is `WordReassemblyGeneral`.
  [Arithmetic.WordReassemblyExample](../src/Arithmetic/WordReassemblyExample.agda) checks an instance.
* [Arithmetic.NormalizedPrice](../src/Arithmetic/NormalizedPrice.agda), [Arithmetic.NormalizedRestriction](../src/Arithmetic/NormalizedRestriction.agda),
  [Arithmetic.PolynomialFactor](../src/Arithmetic/PolynomialFactor.agda), [Arithmetic.PowerComparison](../src/Arithmetic/PowerComparison.agda),
  [Arithmetic.WordPriceLower](../src/Arithmetic/WordPriceLower.agda) (Eto Theorem 3.5): the generic normalized-price
  interface — restriction monotonicity plus copy, product and power laws stated abstractly for any tensor price —
  resolving the gap previously blocking Theorem 3.5's superadditivity step. Proves exact superadditivity
  `R(S) + R(T) ≤ R(S⊕T)` under explicit order assumptions, eliminating polynomial overhead constructively
  (without logarithms or limits), and gives the finite lower comparison `(x+y)^n ≤ (n+1)·R(T⊕U)^n` combining
  `GroupedWordProjection` and `LargestGroup`, with zero summands handled separately.
  [Arithmetic.WordPriceLowerExample](../src/Arithmetic/WordPriceLowerExample.agda) checks instances.
* [Arithmetic.NormalizedSum](../src/Arithmetic/NormalizedSum.agda), [Arithmetic.BalancedTensorSum](../src/Arithmetic/BalancedTensorSum.agda),
  [Arithmetic.WordPriceUpper](../src/Arithmetic/WordPriceUpper.agda) (Eto Theorem 3.5(a)): `NormalizedSum.Binary.Step`
  bounds the price of an entrywise sum of two tensors by twice a common bound, with zero tensors removed by
  `Tensor.Zero.test`. `BalancedTensorSum.Bounds.balanced` bounds `n+1` summands by `1+2n` copies of that bound.
  `WordPriceUpper.Upper.Assembly` uses restrictions for padding and reassembly to bound powers of direct sums.
* [Arithmetic.WordReassemblyGeneral](../src/Arithmetic/WordReassemblyGeneral.agda) and
  [Arithmetic.DegreeScatter](../src/Arithmetic/DegreeScatter.agda) construct those restrictions over any
  commutative semiring at every positive arity. In `Words.reassemble`, the first leg selects a word.
  If another leg disagrees, the entry vanishes. Otherwise the coordinate lies in the image of the word scatter.
  `Groups.pad` uses one shared copy label to select the same word on all legs. `Groups.equality` sums
  the resulting tensors by degree, and `Groups.assemble` converts that equality into a restriction.
  [Examples](../src/Arithmetic/DegreeScatterExample.agda) check the empty word and two distinct words of weight one.
* [Arithmetic.DirectSumAdditivity](../src/Arithmetic/DirectSumAdditivity.agda) proves the normalized algebraic
  implication in [Eto, Theorem 3.5(a)](https://hexagonmath.org/pdf/2612.04265v1#page=10).
  Given `Normalized` and `Binary.Step`, `Prices.upper` bounds `R(S⊕T)^n` by `(1+2n)·(R(S)+R(T))^n`.
  Under Archimedean comparison and order reflection by positive powers, `Prices.additive` gives
  `R(S⊕T) ≈ R(S)+R(T)`, including zero summands. Neither proof requires deciding tensor equality.
* [Arithmetic.SelectionScatter](../src/Arithmetic/SelectionScatter.agda): for an injective `e : Fin m → Fin n` over a
  commutative semiring, `selection i j = I (e i) j` and `scatter j i = I j (e i)`. `Injective.selection-scatter`
  is `selection · scatter ≋ I`. `extend-hit` and `extend-miss` are the entrywise zero-extension formula.
  Rectangular semiring form of the square identity in `Matrix.DeterminantReindex`.
  [Arithmetic.SelectionScatterExample](../src/Arithmetic/SelectionScatterExample.agda) checks `Fin 2 → Fin 3` over ℕ.
* [Arithmetic.WordDisjoint](../src/Arithmetic/WordDisjoint.agda): corollary of `GroupedWordProjection.emb-word`.
  Distinct words have disjoint images under `emb` on one leg (`disjoint`).
  [Arithmetic.WordDisjointExample](../src/Arithmetic/WordDisjointExample.agda) checks the two words of length 1 on `Fin 2`.
* [Arithmetic.ScatterRestriction](../src/Arithmetic/ScatterRestriction.agda): legwise lift of `scatter`.
  `zero-extend-restricts` is `Restricts T (act (scatterMaps es) T)`, so the unpadded tensor restricts to its zero
  extension. `on-image` and `off-image` are the entrywise formula, including the empty shape and a zero-dimensional
  leg. This is the padding direction. It does not specialize the injections to `emb`.
  [Arithmetic.ScatterRestrictionExample](../src/Arithmetic/ScatterRestrictionExample.agda) checks the same `Fin 2 → Fin 3`
  leg and the empty shape over ℕ.
* [Arithmetic.WordClassification](../src/Arithmetic/WordClassification.agda): both round trips for
  `GroupedWordProjection.emb`. `blockOf` reads the block index of a power coordinate, `emb-retract` rebuilds the
  coordinate, and `emb-section` recovers the block from `emb w b` after transporting along `emb-word`.
  `emb-injective` is the resulting dependence of the word and the block on the embedded coordinate. The successor
  case copies the two alphabets and does not abstract `d + e`.
  [Arithmetic.WordClassificationExample](../src/Arithmetic/WordClassificationExample.agda) checks `d = e = 1` over ℕ,
  including both words of length 1.
* [Arithmetic.WordScatter](../src/Arithmetic/WordScatter.agda): for one fixed Boolean word `w`, `emb w` is injective
  on the block index. `SelectionScatter.Injective` then gives `selection · scatter ≋ I`, together with `extend-hit`
  and `extend-miss`, for that embedding. The word component of `WordClassification.emb-injective` is a loop
  `w ≡ w`; decidable equality of `Vec Bool` makes that loop `refl` (`Decidable⇒UIP.≡-irrelevant`), so the
  transported block equality is an equality of block indices.
  [Arithmetic.WordScatterExample](../src/Arithmetic/WordScatterExample.agda) checks the diagonal entry 1 for
  `d = e = 1` and the word `true ∷ []` over ℕ.
* [Arithmetic.CornerRoute](../src/Arithmetic/CornerRoute.agda), [Arithmetic.CornerIteration](../src/Arithmetic/CornerIteration.agda),
  [Arithmetic.DegreePrice](../src/Arithmetic/DegreePrice.agda), [Arithmetic.MovingLegs](../src/Arithmetic/MovingLegs.agda),
  [Arithmetic.DiscreteChord](../src/Arithmetic/DiscreteChord.agda), [Arithmetic.PricedDegree](../src/Arithmetic/PricedDegree.agda)
  (Eto Theorem A.11, research-agent handoff): interior degree selection, mixed-corner induction, rational
  convexity and translation invariance under explicit assumptions, replacing exponential degree selection with
  direct price comparisons. [Arithmetic.DegreePriceExample](../src/Arithmetic/DegreePriceExample.agda) and
  [Arithmetic.DiscreteChordExample](../src/Arithmetic/DiscreteChordExample.agda) check instances.
* [Arithmetic.UnitLabelPrefix](../src/Arithmetic/UnitLabelPrefix.agda), [Arithmetic.TensorPrefixPush](../src/Arithmetic/TensorPrefixPush.agda),
  [Arithmetic.PlacementPrefix](../src/Arithmetic/PlacementPrefix.agda), [Arithmetic.HullPrefix](../src/Arithmetic/HullPrefix.agda),
  [Arithmetic.HullForget](../src/Arithmetic/HullForget.agda) (Eto §3, A.1(a), rows P4/P6/P8): realizes a shared
  label on a mask and proves singleton extension and unit entries (`UnitLabelPrefix`); specifies the shared-label
  push along an injection and derives inactive-prefix transport (`TensorPrefixPush`); characterizes the tensor
  prefix push and iterates the single empty-fibre price law (`PlacementPrefix`); transports the convex
  certificate back to the original mask via its exact image (`HullPrefix`); keeps the weighted point while
  forgetting inactive convex sites (`HullForget`).
* [Arithmetic.PlanarChord](../src/Arithmetic/PlanarChord.agda), [Arithmetic.PlacementMotion](../src/Arithmetic/PlacementMotion.agda),
  [Arithmetic.PlanarTranslation](../src/Arithmetic/PlanarTranslation.agda) (Eto Theorem A.11(b),(c)): constructs
  rational chords between arbitrary placements without dividing prices and telescopes one-leg transport estimates
  over finite placements (`PlanarChord`); derives rational convexity from midpoint convexity without continuity
  (`PlacementMotion`, A.11(b)); derives translation invariance from local motion bounds and joint midpoint
  convexity (`PlanarTranslation`, A.11(c)). [Arithmetic.PlanarChordExample](../src/Arithmetic/PlanarChordExample.agda)
  checks endpoint weights and a signed one-third planar chord. The remaining challenge is A.11(a) for concrete
  tensor prices; these proofs explicitly identify the assumptions it must supply.
* [Arithmetic.RankLossThreshold](../src/Arithmetic/RankLossThreshold.agda) (Eto Proposition 5.5): `relative-rank`
  is the quotient comparison, and `rank-loss-threshold` feeds it to `rank-loss-budget`. The call does not turn a
  price into a rank. [Arithmetic.RankLossThresholdExample](../src/Arithmetic/RankLossThresholdExample.agda) checks
  the comparison at one tuple and `3 ^ 4 ≡ 81`.
* [Arithmetic.TwoSiteNormalForm](../src/Arithmetic/TwoSiteNormalForm.agda): a matrix `X = U · V` with a left inverse
  of `U` and a right inverse of `V` restricts both ways to the rank-sized identity (`from-identity`, `to-identity`).
  [Arithmetic.TwoSiteNormalFormExample](../src/Arithmetic/TwoSiteNormalFormExample.agda) checks a 2×3 rank-1 factorization over ℕ.
* [Arithmetic.TwoSitePrice](../src/Arithmetic/TwoSitePrice.agda) (Eto Proposition 5.5): both restrictions and
  antisymmetry give `grouped`, identifying the price with `r` copies of the unit. `identity-price` is the shared-wire
  law on the identity matrix. Positive width is used only by `unscale` to cancel a scaled comparison. `zero-approximant`
  is the zero law. The division of a geometric functional by the distance is not performed.
  [Arithmetic.TwoSitePriceExample](../src/Arithmetic/TwoSitePriceExample.agda) checks the identity entry and the two laws
  against an arbitrary normalized price.
* [Arithmetic.CutExcess](../src/Arithmetic/CutExcess.agda) (Eto A.6–A.10): `from-widths` is `e⁺ + e⁻ ≤ e(Z)` for one
  inhabited cut, from width additivity, hull invariance, flatness and submodularity.
  [Arithmetic.CutExcessExample](../src/Arithmetic/CutExcessExample.agda) checks one numerical cut.
* [Arithmetic.CutInduction](../src/Arithmetic/CutInduction.agda): if every leaf excess is nonnegative and each parent
  bounds the sum of its children, `nonnegative` holds at every node. `retainˡ` and `retainʳ` discard a nonnegative sibling.
  [Arithmetic.CutInductionExample](../src/Arithmetic/CutInductionExample.agda) checks a two-leaf tree of excess 4.
* [Arithmetic.SupportingCuts](../src/Arithmetic/SupportingCuts.agda): `supporting` keeps `e(target) ≤ e(initial)` along a
  chain that retains a nonnegative sibling or skips a comparison already bounded by the excess. `at-hull` transports the
  bound across an auxiliary region of equal excess.
  [Arithmetic.SupportingCutsExample](../src/Arithmetic/SupportingCutsExample.agda) checks `1 ≤ 4` on the same tree.
* [Arithmetic.FarPointSqueeze](../src/Arithmetic/FarPointSqueeze.agda): `squeeze` instantiates `LinearOverhead.Archimedean`
  and concludes that a nonnegative excess bounded by one constant at every positive multiple is zero.
  [Arithmetic.FarPointSqueezeExample](../src/Arithmetic/FarPointSqueezeExample.agda) checks the zero excess.
* [Arithmetic.ProjectionCut](../src/Arithmetic/ProjectionCut.agda): `Interval.length-add` is
  `(b − a) + (d − c) = (max(b, d) − min(a, c)) + (min(b, d) − max(a, c))` for overlapping ordered intervals.
  `width-add` transports it along supplied projections.
  [Arithmetic.ProjectionCutExample](../src/Arithmetic/ProjectionCutExample.agda) checks one overlap.
* [Arithmetic.SquareResidual](../src/Arithmetic/SquareResidual.agda): if coefficients below `h` vanish and those from
  `h + suc D` vanish, `residual h p` has degree at most `D` and `residual-constant` equates its constant term with
  coefficient `h`. `residual-shift` is the factorization `X^h` times that residual. No Vandermonde inverse is used.
  [Arithmetic.SquareResidualExample](../src/Arithmetic/SquareResidualExample.agda) checks a constant shift.
* [Arithmetic.SquareCentrePolynomial](../src/Arithmetic/SquareCentrePolynomial.agda) (Eto Theorem 7.8): `centrePoly` is
  `Σ c⁻¹(g,g′) · ℓ^g · m^{g′} · ε^{g²+g′²}`. `coefficient` is that sum at degree `d`. `degree-bound` vanishes above
  `2(q ∸ 1)²`. `cleared` multiplies a coefficient back by the weight entry. The inverse is entrywise.
  [Arithmetic.SquareCentrePolynomialExample](../src/Arithmetic/SquareCentrePolynomialExample.agda) checks the degree-0
  value `+1` on `Fin 1` over ℤ.
* [Arithmetic.SquarePowerWeights](../src/Arithmetic/SquarePowerWeights.agda): `power-entry` and `power-inverse` identify
  the fourth Kronecker power of a weight with the product of two squares along the coordinate bijection
  `Fin((q·q)·(q·q)) ≃ Fin(q⁴)`.
  [Arithmetic.SquarePowerWeightsExample](../src/Arithmetic/SquarePowerWeightsExample.agda) checks the sign product `+1` on `Fin 2`.
* [Arithmetic.SquareOffDiagonal](../src/Arithmetic/SquareOffDiagonal.agda): `supply-off-left` and `supply-off-right` send a
  supply entry to zero when either opposite pair of labels differs. `action-off` keeps an arbitrary left factor at zero.
  [Arithmetic.SquareOffDiagonalExample](../src/Arithmetic/SquareOffDiagonalExample.agda) checks a `Fin 2` mismatch over ℕ.
* [Arithmetic.SquareFixedLoss](../src/Arithmetic/SquareFixedLoss.agda): `fixed-loss` is one call to the same
  `Archimedean` field. Grouping charges `n + 1` letters, so the bound that remains is `output ≤ input ∙ L (q ∸ 1)`, not
  `output ≤ input`.
  [Arithmetic.SquareFixedLossExample](../src/Arithmetic/SquareFixedLossExample.agda) checks the case `q = 1`, where the
  remaining charge is zero.
* [Arithmetic.SquareCoefficientShift](../src/Arithmetic/SquareCoefficientShift.agda): `shifted-constant` moves a supplied
  value of coefficient `6n²` to the constant term of the residual. `constant-wires` factors two identity entries on a
  paired alphabet. `off-left-constant` and `off-right-constant` send that constant term to zero off either diagonal.
  The equality of the leading coefficient with the filtered centre sum is a hypothesis.
  [Arithmetic.SquareCoefficientShiftExample](../src/Arithmetic/SquareCoefficientShiftExample.agda) checks the zero cutoff
  on `Fin 1` over ℤ.

## Polynomial charges, diagonal shifts and shared-label fusion

Source: Tokuhiro Eto, *The Integers We Thought We Knew*, [arXiv:2612.04265v1](https://hexagonmath.org/pdf/2612.04265v1),
Theorems 3.5 and 7.8. These lemmas do not assemble either theorem.
`SquareFilterInterchange.At.exchanged` moves both node sums past the centre sums.
`SquareAlphabetPrice.Cost.Squares.lift` and `SquareValue.Bounds.exact` compare alphabets only under a
five-site hypothesis. The five-leg action identity remains a hypothesis of
`SquareLeadingAction.Agree.matched`. Logarithmic normalization is not treated. The variational
characterization of canonical flags is not treated in this section.

* [Arithmetic.LabelPower](../src/Arithmetic/LabelPower.agda): `B s n = (n + 1)^s ∸ 1`, `closed` is
  `1 + B s n = (1 + n)^s`, and `lift` sends `1 + n ≤ (1 + a)(1 + b)` to the same inequality for `B`.
  The case `s = 0` is included.
  [Arithmetic.LabelPowerExample](../src/Arithmetic/LabelPowerExample.agda) checks `s = 0` and `s = 2`.
* [Arithmetic.PowerGrouping](../src/Arithmetic/PowerGrouping.agda): `powers` transports `LinearOverhead.Grouping`
  across `B s`.
* [Arithmetic.PolynomialCharge](../src/Arithmetic/PolynomialCharge.agda): over an ordered commutative monoid,
  `At.remove` deletes the grouped charge from every repetition, and `At.from-positive` does so from the
  positive repetitions when the monoid unit is at most the charge of zero labels.
* [Arithmetic.CoefficientSum](../src/Arithmetic/CoefficientSum.agda): `coeff-sum` commutes `coeff` with a
  `Fin`-indexed sum of list polynomials, including the empty sum. The list representation needs a commutative ring.
* [Arithmetic.LeadingProduct](../src/Arithmetic/LeadingProduct.agda): if `p` vanishes below `a` and `q` below `b`,
  `below` says `pq` vanishes below `a + b` and `leading` says the coefficient there is the product of the
  two coefficients. The product may still vanish. The cases `a = 0` and `b = 0` are included.
* [Arithmetic.ResidualDegree](../src/Arithmetic/ResidualDegree.agda): `split` divides a sum over `Fin (cap + 1)`
  into the prefix `i ≤ t` and a zero tail, for `t ≤ cap`. `prefix` is the convolution form. The cut is a
  comparison, not truncated subtraction alone.
* [Arithmetic.DegreeTuples](../src/Arithmetic/DegreeTuples.agda): `split` takes a label in
  `Fin ((cap + 1)^(r + 1))` to a head digit and `r` residual digits, and `reindex` transports a finite sum
  along that bijection. The identity is additive. It is invoked through `Matrix.Kronecker.sum-combine`, whose
  ambient structure is a commutative semiring.
* [Arithmetic.SquareFilterSum](../src/Arithmetic/SquareFilterSum.agda): `Product.separate` is
  `Σᵢ Σⱼ fᵢ gⱼ = (Σᵢ fᵢ)(Σⱼ gⱼ)` over a commutative semiring. `Diagonals` instantiates it with the two
  diagonal filters; that instance uses the list polynomials, hence a commutative ring.
* [Arithmetic.SquareMonomialShift](../src/Arithmetic/SquareMonomialShift.agda): `below` and `carry` identify
  the coefficient of `w · ε^a · p`. It is zero for degrees below `a` and `w` times the residual coefficient
  otherwise. `Diagonals` supplies the two diagonal weights and degrees.
* [Arithmetic.SquareWeightUnits](../src/Arithmetic/SquareWeightUnits.agda): `preserved` keeps a pointwise
  reciprocal of a nonzero rational square weight under `SquarePowerWeights.power-entry` at the fourth power.
  `at-zero` is the zeroth power. The index is the paired alphabet.
* [Arithmetic.SquareCentreShift](../src/Arithmetic/SquareCentreShift.agda): `Shift.coefficient` writes the
  coefficient of `(ω · ε^a) · O · (ω′ · ε^b)` as `Σ_g Σ_{g′} piece`. `piece` is `ω · ω′ · amplitude(g, g′)`
  when `deg(g, g′) + a + b = t` and zero otherwise. `Centre.coefficient` supplies the inner double sum.
  The node sums are not opened. The list product needs a commutative ring.
  [Arithmetic.SquareCentreShiftExample](../src/Arithmetic/SquareCentreShiftExample.agda) checks alphabet 1:
  degree 0 is 0 and degree 1 is 3.
* [Arithmetic.SquareFilterInterchange](../src/Arithmetic/SquareFilterInterchange.agda): `At.exchanged`
  moves both node sums past both centre sums. `degree` is `square-exponent` and takes no node index,
  so `nodes-out` lets that test leave the node sums. `filters` identifies the separated product with
  `SquareFilterPair.paired`. The resulting centre sum is `SquareLeadingTerm.coefficient`. The leading
  value is not recomputed. The sum exchange is semiring distributivity; the filters use a commutative ring.
  [Arithmetic.SquareFilterInterchangeExample](../src/Arithmetic/SquareFilterInterchangeExample.agda) checks
  five nodes and `n = 1`: the node-outside sum is 1 at degree 6 and 0 at degree 5.
* [Arithmetic.SquareLeadingAction](../src/Arithmetic/SquareLeadingAction.agda): `Agree.matched` is the
  `Lead (6n²)` hypothesis of `ListMapDegeneration.restrict` for a list polynomial that agrees with
  `SquareLeadingTerm.coefficient` through degree `6n²`. The value is `δ(v₁, v₂) · δ(u₁, u₂)`.
  Coefficients above `6n²` are free. `off` uses `SquareOffDiagonal.action-off` when a wire label
  differs, and `factor` uses `SquareWireDelta.I-combine`. The five-leg action identity is still a
  hypothesis.
  [Arithmetic.SquareLeadingActionExample](../src/Arithmetic/SquareLeadingActionExample.agda) checks
  `ε⁶` on five nodes at `n = 1`: degree 0 is 0 and degree 6 is 1.
* [Arithmetic.SquareNodePolynomial](../src/Arithmetic/SquareNodePolynomial.agda) proves `Expanded.coeff-expanded` at every degree by converting finite matrix sums to bounded natural sums. For separated nodes, a centre at index 2n, more than 4n nodes, entrywise units and labels at most n, `Expanded.leading` gives leading value δ(v₁,v₂)·δ(u₁,u₂) at degree 6n². [Two-label example](../src/Arithmetic/SquareNodePolynomialExample.agda). The equality of this polynomial with the matched five-leg action remains open.
* [Arithmetic.SquareFiniteWeight](../src/Arithmetic/SquareFiniteWeight.agda): `weight` extends `C` and `D` with `C i j * D i j ≈ 1#` to a `Weight (ℕ × ℕ)`. `entry-agrees` and `inverse-agrees` hold at `(toℕ i, toℕ j)`. Both components are `1#` outside that square, and for `q = 0` the square is empty. [Example](../src/Arithmetic/SquareFiniteWeightExample.agda) over ℤ.
* [Arithmetic.SquareDeltaFin](../src/Arithmetic/SquareDeltaFin.agda): `δ≈I` is `Leading.δ (toℕ i) (toℕ j) ≈ I i j`, by injectivity of `toℕ`, `I-diag` and `I-off`. [Example](../src/Arithmetic/SquareDeltaFinExample.agda) checks one equal pair and one unequal pair over ℤ by `refl`.
* [Arithmetic.SquarePairedTarget](../src/Arithmetic/SquarePairedTarget.agda): `U` is the product of the two identity matrices on `Fin (q·q)`. The legs are a, a′, b, b′ and a singleton at O. `decoded` is four component deltas by `I-combine`. `off` is `0#` when either primary label differs. `one` is `1#` on a fully matched index. [Example](../src/Arithmetic/SquarePairedTargetExample.agda) over ℕ.
* [Arithmetic.SquareSupplyTensor](../src/Arithmetic/SquareSupplyTensor.agda): `At.S` is `supply-entry` on indices packed by `combine`, outer component first. `decoded` and `combine-eq` are that reading. `matched` is `C(h, k)` when the primary labels agree and the node labels equal the centre labels. `off` is `0#` on either primary mismatch, by `supply-off-left` and `supply-off-right`. `SquareWireSupply.supply` is not re-proved. [Example](../src/Arithmetic/SquareSupplyTensorExample.agda) over ℕ with `q = 2` and `L = 1`.
* [Arithmetic.SquareSumAction](../src/Arithmetic/SquareSumAction.agda): for a commutative semiring and any `f : Fin q → Fin L → Carrier`, `node-sum` is `Σ_p δ(h₀, h(p)) · f(h(p), i(p)) ≈ Σ_i f(h₀, i)`, by `sum-combine` and `delta-left`. [Example](../src/Arithmetic/SquareSumActionExample.agda) is the row sum 17.
* [Arithmetic.SquareMonomialProduct](../src/Arithmetic/SquareMonomialProduct.agda): `monomial-product` is `M(a, r) · M(b, s) ≈ₚ M(a·b, r + s)` at every degree, by `below`, `carry`, `monomial-hit` and `monomial-miss`. A zero factor and unequal list lengths are included. [Example](../src/Arithmetic/SquareMonomialProductExample.agda) over ℤ.
* [Arithmetic.SquareNodePowers](../src/Arithmetic/SquareNodePowers.agda): `pw-^` is `pw x n ≈ x ^ n`. `nodeˡ` and `nodeʳ` identify the paired vertex powers times `x ^ g` with the exponent in `filter-power`, by `pw-+`. `Factors.atˡ` and `Factors.atʳ` are `Nodes.factorˡ` and `factorʳ`. [Example](../src/Arithmetic/SquareNodePowersExample.agda) over ℤ.
* [Arithmetic.SquareNodeDegree](../src/Arithmetic/SquareNodeDegree.agda): `node-exponent≡` equates the four vertex ε-exponents plus `g² + g′²` with `square-exponent`. `WithDegree.degree≡` uses `Centre.deg`. Both sides use the same truncated subtractions, so the exactness hypotheses of `square-exponent-identity` are not required. [Example](../src/Arithmetic/SquareNodeDegreeExample.agda) is 0 at `n = 0` and 26 at one exact positive tuple.
* [Arithmetic.SquareCentreMap](../src/Arithmetic/SquareCentreMap.agda): `restrict` reads a weight on `ℕ × ℕ` through `toℕ`. `Leg.decoded` places `Centre.centrePoly` at the `remQuot` column of a `1 × (L·L)` matrix. `entry-bound` is `Centre.degree-bound`. [Example](../src/Arithmetic/SquareCentreMapExample.agda) is the constant `+ 1` on `Fin 1`.
* [Arithmetic.SquareVertexMaps](../src/Arithmetic/SquareVertexMaps.agda): `A`, `A′`, `B` and `B′` are matrices over `R[ε]`. A matching primary label stores the `Diagonal` monomial, and a mismatch stores the zero polynomial. `a-hit` and `a′-hit` evaluate to `a-entry` and `a′-entry`. `B` and `B′` reuse those proofs through `Diagonal′`. [Example](../src/Arithmetic/SquareVertexMapsExample.agda) over ℚ. The five-leg contraction is not formed.
* [Arithmetic.SquarePowerRestriction](../src/Arithmetic/SquarePowerRestriction.agda): `Five.restricted`
  is `ListMapDegeneration.restrict` for five source legs and five target legs. The copy count is
  `(1 + k·6n²)⁴`. The entrywise `Lead (6n²)` hypothesis remains an argument. The alphabet is the
  leg dimensions.
  [Arithmetic.SquarePowerRestrictionExample](../src/Arithmetic/SquarePowerRestrictionExample.agda) checks
  that one power at cutoff 6 uses `7⁴ = 2401` copies.
* [Arithmetic.SquarePreflatBound](../src/Arithmetic/SquarePreflatBound.agda): `Prices.Five.compared` is
  `PreflatDegeneration.Prices.monotone` at cutoff `6n²`. `route` is the `(1 + k·6n²)⁴` restriction.
  A nonzero entry and the absence of zero divisors give the positive-power witnesses. No normalized
  price and no sum law are used.
  [Arithmetic.SquarePreflatBoundExample](../src/Arithmetic/SquarePreflatBoundExample.agda) checks the
  zero price of the constant tensor 3 on five constant legs at cutoff 0.
* [Arithmetic.SquareAlphabet](../src/Arithmetic/SquareAlphabet.agda) proves `square-power` and propagates entrywise inverses (`units`) over a commutative semiring. [Example](../src/Arithmetic/SquareAlphabetExample.agda)
* [Arithmetic.SquareAlphabetPrice](../src/Arithmetic/SquareAlphabetPrice.agda) proves `Cost.Squares.lift` for [Eto, Theorem 7.8, p. 34](https://hexagonmath.org/pdf/2612.04265v1#page=34). The lower bound assumes the single-alphabet comparison, price congruence and power upper bound, wire grouping, monotonicity and growth, order cancellation and Archimedean comparison. [Example](../src/Arithmetic/SquareAlphabetPriceExample.agda)
* [Arithmetic.StarRestriction](../src/Arithmetic/StarRestriction.agda) gives a restriction from a star to any finite tensor with a singleton centre (`prepare`). [Example](../src/Arithmetic/StarRestrictionExample.agda)
* [Arithmetic.SquareValue](../src/Arithmetic/SquareValue.agda) combines this upper bound with the alphabet argument (`Value.Bounds.exact`). Equality with the four-wire charge assumes the star budget, singleton erasure, restriction and power price laws, ordered wire arithmetic and the five-site comparison for every positive alphabet with entrywise units. The [example](../src/Arithmetic/SquareValueExample.agda) uses zero price. The five-site comparison and logarithmic normalization remain open.
* [Arithmetic.DirectSumFold](../src/Arithmetic/DirectSumFold.agda): for equal nonempty shapes,
  `fold-restricts` realises the entrywise sum as a restriction of the direct sum by the fold matrix
  `[I I]` on each leg. A zero leg dimension is included. No entry is tested for zero.
* [Arithmetic.AdditiveSumBound](../src/Arithmetic/AdditiveSumBound.agda): `Bound.step` is
  `NormalizedSum.Binary.Step`. The argument is subadditivity of an equal direct sum.
  `fold-restricts` and `Normalized.restriction` bound the entrywise sum by that direct sum, and
  addition monotonicity doubles the price bound. `Sum` passes the step to
  `DirectSumAdditivity.Prices.additive`. Archimedean comparison and reflection of the order along
  positive powers remain hypotheses.
  [Arithmetic.AdditiveSumBoundExample](../src/Arithmetic/AdditiveSumBoundExample.agda) checks that the
  empty shape doubles to the empty zip and that `1 + 1 ≤ 2 + 2`.
* [Arithmetic.NonzeroTensorPower](../src/Arithmetic/NonzeroTensorPower.agda): over a commutative semiring,
  `Powers.powered` repeats a nonzero entry through every positive legwise power when a product is zero only
  if a factor is zero. `Powers.present` turns one nonzero entry into the negation of `IsZero`. The zeroth
  power is the constant 1 and is not claimed to be nonzero.
  [Arithmetic.NonzeroTensorPowerExample](../src/Arithmetic/NonzeroTensorPowerExample.agda) checks the values
  3 and 9 on `Fin 2`.
* [Arithmetic.PreflatDegeneration](../src/Arithmetic/PreflatDegeneration.agda): `Prices.monotone` bounds the
  additive price of the target by the price of the source. The argument is `MapDegeneration.Powers.restrict`,
  the restriction law on nonzeros, scaling of positive powers, and the shared copy charge
  `L(B(m − 1, k·h))`. Nonzero witnesses are supplied for every positive power. No normalized price and no
  sum law are used.
  [Arithmetic.PreflatDegenerationExample](../src/Arithmetic/PreflatDegenerationExample.agda) checks the zero
  price of the constant tensor 3 under multiplication by `X`.
* [Arithmetic.UnitFusion](../src/Arithmetic/UnitFusion.agda): `Δ q ds` is `CopyRestriction.unit q ds`.
  `contracted` is `Σᵢ Δ(i, x) Δ(i, y) ≈ Δ(x, y)` by `unit-entry` and concatenation of the pure diagonal
  values. Either external shape may be empty, and `q = 0` is included. `scalar` says the empty shape is
  `q × 1#`, and `closed` is the fully contracted case.
  [Arithmetic.UnitFusionExample](../src/Arithmetic/UnitFusionExample.agda) checks the scalars 2 and 0 and one
  matching external letter.
* [Arithmetic.UnitFusionClient](../src/Arithmetic/UnitFusionClient.agda): `fusion` is that contraction as a
  one-branch `WireRewrite`, and `spectator` is `WireRewrite.substitute` applied to it.
  `SquareWireSupply.restrictO` sums the centre selector `δ(a,c)·δ(b,d)`, not `CopyRestriction.unit`.
  `PayloadSplit` equates a concatenated vector with a product of blocks and has no coefficient sum.
  Neither is rewritten.
  [Arithmetic.UnitFusionClientExample](../src/Arithmetic/UnitFusionClientExample.agda) checks that a
  spectator 3 sends both sides to 6 on alphabet 2.

**Remaining gaps.** The mean-width theorem (3.4) and the universal-square-value theorem (7.8) are not assembled.
`CutExcess`, `CutInduction`, `SupportingCuts`, `FarPointSqueeze` and `ProjectionCut` are the one-cut, inductive and
interval pieces of A.6–A.10. `SquareCentrePolynomial`, `SquarePowerWeights`, `SquareOffDiagonal`, `SquareFixedLoss`,
`SquareResidual` and `SquareCoefficientShift` are coefficient identities for 7.8 and do not use Vandermonde inversion.
`SquareFilterInterchange.At.exchanged` is proved. The ten input lemmas
`SquareFiniteWeight`, `SquareDeltaFin`, `SquarePairedTarget`, `SquareSupplyTensor`,
`SquareSumAction`, `SquareMonomialProduct`, `SquareNodePowers`, `SquareNodeDegree`,
`SquareCentreMap` and `SquareVertexMaps` are in this revision. Six further lemmas are
one commit each on top of `4e46983` and are not in this revision:
`SquareTargetAlive.alive` (`09c9acf`, positive powers of `U` are nonzero at a matched index),
`SquarePolynomialMaps.At.maps` (`fd399a0`, the five polynomial matrices as one `Maps`),
`SquareRationalInputs.Inputs` (`6bc46e2`, the rational nodes and finite square weight),
`SquareTargetLead.At.lead` (`17488f9`, `Expanded.leading` at the paired output entry),
`SquareSupplyRestriction.At.supply-restricts` (`b866290`, `supply` as a `Restricts` witness),
and `SquareTermProduct.At.summand≈term` (`35fcdb6`, one matched summand equals `Expanded.term`).
`SquareNodeBlock` has not been started. The five-leg contraction (`SquareActionCollapse`,
`SquareActionLead`), the five-site comparison assumed by `Cost.Squares.lift` and
`Value.Bounds.exact`, logarithmic normalization, the analytic limits, and the assembly of 7.8 are open. The Smith–Eto comparison
(Proposition 5.5) has the relative threshold `RankLossThreshold` and the two-site price `TwoSitePrice`; the
division of a geometric functional by the distance remains open. For Theorem 3.5(a), `WordReassemblyGeneral` and
`DegreeScatter` construct the padding and reassembly restrictions at every positive arity, and
`DirectSumAdditivity.Prices.additive` gives `R(S⊕T) ≈ R(S)+R(T)` under Archimedean comparison and order reflection
by positive powers. Instantiating those normalized laws and order hypotheses from a real flat at positive width
remains open. For Theorem A.11, A.11(b) and A.11(c) are proved under explicit assumptions
(`PlacementMotion`, `PlanarTranslation`); A.11(a) for a concrete tensor price is the remaining mathematical
challenge.

**Reading for the open obligations.** None of these sources is an Agda proof, and none discharges a hypothesis named above.

* Five-leg action and five-site comparison. The calculation to formalize is Eto, Theorem 7.8, [pp. 33–34](https://hexagonmath.org/pdf/2612.04265v1#page=33). It remains a hypothesis of `SquareLeadingAction.Agree.matched`, `SquareAlphabetPrice.Cost.Squares.lift` and `SquareValue.Bounds.exact`. The star restriction used for the matching upper bound is Eto, Theorem 7.7, p. 33, and is `StarRestriction.prepare`. The several-segment and growing-alphabet extensions are the same argument in Eto; `SquareFixedLoss.fixed-loss` is only the one-letter Archimedean step.
* Shape of the bound 4 log q. A spectral point with P(⟨q⟩) = log q assigns 4 log q to four such wires. The axioms are V. Strassen, *The asymptotic spectrum of tensors*, J. Reine Angew. Math. 384 (1988), 102–152, [doi:10.1515/crll.1988.384.102](https://doi.org/10.1515/crll.1988.384.102), open copy [eudml.org/doc/153001](https://eudml.org/doc/153001). Exposition: A. Wigderson and J. Zuiddam, *Asymptotic spectra: theory, applications, and extensions*, Bull. Amer. Math. Soc. 63 (2026), 199–331, [doi:10.1090/bull/1880](https://doi.org/10.1090/bull/1880). Support functionals, which are spectral points built from diagonal supports, are explained by M. Christandl, P. Vrana and J. Zuiddam, *Universal points in the asymptotic spectrum of tensors*, J. Amer. Math. Soc. 36 (2023), 31–79, [doi:10.1090/jams/996](https://doi.org/10.1090/jams/996), preprint [arXiv:1709.07851](https://arxiv.org/abs/1709.07851). Those papers do not contain the five-leg identity.
* Logarithmic normalization in Theorem 3.5. The same Strassen axioms are the Archimedean comparison and the reflection of aⁿ ≤ bⁿ still assumed by `DirectSumAdditivity.Prices.additive`. `BalancedSumPrice` is the binary-tree bound and is not yet connected to a flat sum law.
* Theorem 3.4, the progression-free family. `TriangleSupport` takes the set as an argument. A construction is M. Elkin, *An improved construction of progression-free sets*, Israel J. Math. 184 (2011), 93–128, [arXiv:0801.4310](https://arxiv.org/abs/0801.4310). F. A. Behrend, *On sets of integers which contain no three terms in arithmetical progression*, Proc. Natl. Acad. Sci. USA 32 (1946), 331–332, [doi:10.1073/pnas.32.12.331](https://doi.org/10.1073/pnas.32.12.331), is the classical construction. Z. Kelley and R. Meka, *Strong bounds for 3-progressions*, [arXiv:2302.05537](https://arxiv.org/abs/2302.05537), bound the density from above and do not supply the set.
* Mean width and Lemma A.8. The finite width identity is Theorem 5.3, §5.2, of the [Euclidean preprint](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25) already cited for `ProjectionWidth` and `TriangleSupport`. `CutExcess`, `CutInduction`, `SupportingCuts`, `FarPointSqueeze` and `ProjectionCut` are the one-cut pieces. The limit that sends the excess to zero is open. This is separate from the midpoint convexity of Theorem A.11.
* The synchronized-copy count `choose(n,k)` in Theorem 3.5(a) is internal to `WordShuffleProduct` and the word modules above it. No external source is cited for that finite identity.
* HN converse. The missing direction is (2)⇒(3) of Cornut, Proposition 2.12, cited on the `HN.Variational` row. The proved direction is (1)⇒(2).

# Constructive arithmetic tensor geometry: working textbook

Chapters are ordered by mathematical dependency. Status markers: **[checked]** type-checked Agda declaration; **[sketch]** derived proof sketch, not formalized; **[source]** claim read in a source, not verified here; **[open]**.

---

## 1. Finite tensors and their local action
*Agda: `Tensor.Index`, `Tensor.Finite`, `Tensor.Naturality`, `Tensor.FiniteExample`.*

**Motivation.** Tensor rank, restriction and flattening all start from one object: an array of coefficients with
several legs, acted on leg-by-leg by matrices. We need that object, with its action, as a small constructive core
from which everything else is derived.

**Construction.** A *shape* is a list of leg dimensions `[d₁,…,dₙ]`. An *index* is a tuple `(i₁,…,iₙ)` with `iₛ < dₛ`
(a dependent product, by recursion on the list). A *tensor* over a commutative semiring `R` is a function from indices to `R`.
A family of matrices `A = (A₁,…,Aₙ)` with `Aₛ : eₛ × dₛ` acts by
`(A·T)(j) = Σ_i T(i) · Π_s Aₛ(jₛ,iₛ)`.
We compute it one leg at a time (`act`), so the definition is structurally recursive and sums stay one-dimensional.
The type `Maps es ds` is indexed by both shapes, so the leg counts agree by construction.

**Laws (all checked).**
- `act-id`: the family of identity matrices acts as the identity.
- `act-comp`: `(A ⊙ B)·T = A·(B·T)`, where `⊙` multiplies matrices leg by leg.
- `act-cong`, `act-scale`, `act-sum`: `act` respects equality, and is linear (commutes with scalars and finite sums of tensors).
- `act-map`: for a semiring homomorphism `f : R → S`, `f(A·T) = f(A)·f(T)`.
Together these say that "tensors of shape `ds`" is a functor-like action of the monoid of matrix families.
Since index types are defined recursively there is no separate β/η statement for tuples; η for the empty shape is `tt`-uniqueness.

**Example.** Shape `[2,2]`, `T(a,b) = 2a+b+1`, so the rows are `(1,2)` and `(3,4)`. The matrix `[[0,1],[1,0]]` on the first leg
and the identity on the second swaps the rows: `(A·T)(0,0) = T(1,0) = 3`. Agda: `Tensor.FiniteExample.row-swap`, by `refl`.

**Counterexamples.**
- Commutativity is used in `act-scale` (moving a scalar past a matrix entry). Over a noncommutative ring the action of a family
  need not commute with left scalars, so the statement is false in that generality.
- Zero-dimensional legs are allowed: the tensor space is then trivial and every law holds vacuously.
  The empty shape `[]` is a single scalar and `act []` is the identity, not a "rank-r diagonal tensor".

**Constructivity.** Everything is a total function with explicit sums over `Fin d`; no choice, decidable equality or excluded middle is used.
Coefficient equality is a setoid (`_≈ᵗ_`), so no function extensionality is needed.

**Connections.** `act` is the multilinear "mode product" of numerical multilinear algebra; for two legs it is `A T Bᵀ`.
Categorically, matrices over `R` form the Kleisli-like category of finite-dimensional free modules, and `Maps` is its leg-wise product.

**Reuse.** `Matrix.Base` (`·`, `I`, `delta-left`, sum lemmas) from `agda-probability`.

**Provenance.** Cartesian fragment of `TensorK`/`identityK` and the local-action composition in `asymptotic-tensor-rank-semicontinuity`
(`Prerequisites/TensorK.lean`). Our shapes are lists, not arbitrary index types; this is a specialization.

---

## 2. Restriction
*Agda: `Tensor.Restriction`, `Tensor.Product`.*

**Motivation.** To compare tensors we ask whether one can be turned into the other by local operations. A *restriction* `S ≥ T`
is a family `A` with `A·S = T`. We keep `A` as a witness, so restriction is data, not just a truth value.

**Laws.** `restricts-refl` (witness: identities), `restricts-trans` (witness: `⊙`, uses `act-comp`), congruence in both tensors.
Tensor product `S ⊗ T` has shape `ds ++ es`; `act-⊗` shows `(A ++ B)·(S⊗T) = (A·S) ⊗ (B·T)` and `restricts-⊗` that restrictions multiply.
The proof needs `⊗` to be linear in the first argument (`⊗-sum-scale`).

**Example.** `[[1,1]]` (a 1×2 matrix) acting on the vector `(3,4)` gives `7`: `(3,4) ≥ (7)`.

**Counterexample.** `≥` is not symmetric. Over a field, a nonzero vector restricts to every vector of the same length
(take a matrix with the target as its first column), but the all-zero tensor cannot restrict to a nonzero one: `A·0 = 0`.

**Constructivity.** Witnesses compose by explicit matrix multiplication, so a chain of restrictions yields an explicit combined matrix family.

**Connections.** Restriction is the preorder underlying tensor rank and the asymptotic spectrum of tensors (Strassen). Direct sums and the
Kronecker product are what make it a semiring-ordered structure; we have proved the product law, not yet the direct-sum law (open).

**Provenance.** `Restricts`, `Restricts.refl`, `Restricts.trans`, `kroneckerTensor`, `Restricts.kron_congr` in
`asymptotic-tensor-rank-semicontinuity` (`MaxRankBound.lean`, `TensorSemiring.lean`). Our `⊗` keeps the two shapes concatenated
instead of flattening to a product dimension.

---

## 3. Flattening rank across a cut
*Agda: `Tensor.CutRank`, `Tensor.CutLowerBound`, `Tensor.EqualityRank`, `LinearAlgebra.InnerDimension`.*

**Motivation.** Split the legs of a tensor into a left part and a right part. The tensor becomes a matrix (rows indexed by left
indices, columns by right indices). Its rank is the *flattening rank* across the cut; it bounds tensor rank from below and is the
quantity that code connectivity and entanglement across a cut measure.

**Construction.** Instead of reindexing to a matrix we use the factorization form: a tensor `S` of shape `ds ++ es` has
*cut rank at most r* when `S = Σ_{k<r} L_k ⊗ R_k` (`Factor r S`). This is a rank factorization `M = L·R` in tensor clothing.

**Laws.**
- *Monotonicity* (`factor-mono`): if `S` restricts to `T` by a family that acts separately on the two sides (`As ++ Bs`),
  every rank-`r` factorization of `S` gives one of `T`. Proof: `act-sum` and `act-⊗`.
- *Inner dimension* (`identity-factor-≤`): over a finite field, `X·Y = I_r` forces `r ≤ k` for `X : r×k`. Proof: `r = rank I = rank(XY) ≤ rank X ≤ k`.
- *Lower bound* (`lower-bound`): if indices `u_k` (left) and `v_l` (right) satisfy `S(u_k,v_l) = δ_kl` for `k,l<r`, then every
  factorization of `S` has length `≥ r`. Take `X_{km} = L_m(u_k)`, `Y_{ml} = R_m(v_l)`.
- *Equality tensor* (`equality-factor`, `equality-lower`): for `π : Index ds → Fin n`, `ρ : Index es → Fin n`, the 0/1 tensor
  `E(x,y) = [π x = ρ y]` has a factorization of length `n`, and if `π` and `ρ` have sections then no shorter factorization exists:
  the cut rank is exactly `n`.

**Example.** `n = 2`, `π = ρ = id : Fin 2 → Fin 2`. Then `E` is the 2×2 identity matrix, with rank 2.
If `π` is constant, then `E(x,y) = [0 = ρ y]` is a single nonzero row, with rank 1 — and `π` has no section, so the lower bound
does not apply, as it should.

**Counterexample.** Without the sections `u, v` the lower bound fails (the constant `π` above has rank 1, not `n`).
Our proof of `r ≤ k` uses the finite-field rank machinery; the statement is expected to hold over any nonzero commutative ring
by a determinant argument, but that version is not formalized.

**Constructivity.** Upper bounds are explicit factorizations. Lower bounds are explicit sub-blocks `u,v` and the proof extracts
nothing nonconstructive; the finite-field rank machinery is the existing elimination-based development.

**Connections.** `E` is the indicator of an *equivalence-relation-shaped* relation. For a subgroup `C ≤ A×B` the indicator of `C`
has this shape with `π, ρ` the maps to the common quotient `Q ≅ A_C/K_A ≅ B_C/K_B`, so its rank is `|Q| = |A_C||B_C|/|C|` — the
code-cut formula. The identification of `C` with `[π a = ρ b]` is not yet formalized (open; needs the subgroup quotient).

**3.1 Relations with isolated vertices. [checked]** `Tensor.PartialEqualityRank` (agda-linear-algebra, `77d08d7`) uses partial labels `π, ρ : … → Maybe (Fin n)`:
`E(x ++ y) = 1` exactly when `π x = just p`, `ρ y = just p′` and `p = p′` (`E-coefficient`, by collapsing the sum of indicator products). Unsupported (isolated) rows and columns contribute zero,
so they do not inflate the rank. A total-label statement would be false for them. The factorization has length `n` and, given sections `u, v` of the labels, no shorter factorization exists.

**3.2 Difunctional relations. [checked]** A finite relation `R ⊆ Fin a × Fin b` is *difunctional* if `R x y ∧ R x′ y ∧ R x′ y′ ⇒ R x y′` (equivalently `R Rᵒᵖ R = R`).
Then `R x y ⇔ π x = ρ y = just k` for partial labels `π, ρ` into `Fin n`, with a row `u k` and a column `v k` representing each class (`Relation.Difunctional.classes`).
Construction: label a row by its first neighbour; label a column by the label of its first neighbour row (the two agree because two rows sharing a column have equal supports, by difunctionality);
compress the occupied labels to `Fin n` with `Finite.Enum`. Hence the indicator tensor has flattening rank exactly `n` over a finite field (`Tensor.RelationRank.relation-factor`, `relation-lower`).
*Worked example (`Relation.DifunctionalCheck`).* The 3×3 table with rectangles `{0,1}×{0,1}` and `{2}×{2}` is difunctional with `n = 2` (by `refl`); the empty relation has `n = 0`;
`[[1,1],[1,0]]` is rejected by the Boolean checker (`Bad-rejected`).
*Counterexample for the cardinality identity.* Rectangles `1×1` and `2×2` are difunctional with `n = 2`, 3 supported rows, 3 supported columns and 5 related pairs: `|X₀||Y₀| = 9 ≠ n·|C| = 10`.
The identity `|X₀||Y₀| = n·|C|` needs classes of equal shape, as for a subgroup (all classes are cosets of the same kernels). **[sketch]** For a subgroup `C ≤ A×B`, difunctionality follows from
`(x,y) − (x′,y) + (x′,y′) = (x,y′)`, `|X₀| = n|K_A|`, `|Y₀| = n|K_B|`, `|C| = n|K_A||K_B|`, hence `|X₀||Y₀| = n|C|`. **[open]** Formalize the subgroup instance (needs the group enumerations of `agda-finite-fourier`).
The all-field statement holds mathematically; the Agda lower bound currently uses the finite-field rank machinery (`Fin q`), as in Section 3.

**Reuse.** `rank-identity`, `rank-cong`, `rank-productʳ`, `rank≤columns`, `dot-row` from `agda-linear-algebra`.

**Provenance.** `Restricts.flattenMatrix_factor`, `Restricts.flatRank_le` in `asymptotic-tensor-rank-semicontinuity`
(`MaxRankBound.lean`), single-leg flattening there, arbitrary prefix cut here (a constructive generalization, not a port).

---

## 4. Modular valued lattices and relative size
*Agda: `Lattice.Valued`, `Lattice.ValuedExample` (in `agda-tensor-geometry`).*

**Motivation.** For finite subgroups `A, B` of an abelian group, `|A||B| = |A+B||A∩B|`. For subspaces, `dim A + dim B = dim(A+B) + dim(A∩B)`.
Both are the same law, and both give a notion of "how much of `A` lies outside `B`":
the index `[A+B : B]`, or additively `dim(A+B) − dim B`. We isolate the lattice-theoretic content.

**Construction.** A *valuation* on a lattice `L` is a monotone `val : L → ℕ` with `val(a∨b) + val(a∧b) = val a + val b`.
Define `rel a b = val(a∨b) ∸ val b`. By modularity this equals `val a ∸ val(a∧b)`.

**Laws (checked).**
- `rel-zero`: `a ≤ b ⇒ rel a b = 0`.
- `rel-mono-left`: `a ≤ a′ ⇒ rel a b ≤ rel a′ b`.
- `rel-triangle`: `rel a c ≤ rel a b + rel b c`. Proof: modularity applied to `a∨b` and `b∨c`, together with `b ≤ (a∨b)∧(b∨c)` and `a∨c ≤ (a∨b)∨(b∨c)`.
- `rel-sup-le`: `rel(a∨c, b∨c) ≤ rel(a,b)`; `rel-inf-le`: `rel(a∧c, b∧c) ≤ rel(a,b)`.
- `rel-meet`: `rel a b = val a ∸ val(a∧b)` (the second description of the relative size).
- `rel-anti-right`: `b ≤ b′ ⇒ rel a b′ ≤ rel a b`.
- `dist a b = rel a b + rel b a` is symmetric (`dist-comm`) and satisfies `dist-triangle`.
Still to do: contraction under monotone maps (`rel(f a, f b) ≤ rel(a,b)`), and concrete subspace/subgroup instances.

**Example.** The chain `(ℕ, max, min)` with `val = id` (`Lattice.ValuedExample`): `rel a b = a ∸ b`, and the triangle law is `a ∸ c ≤ (a∸b)+(b∸c)`.
Subspaces of `𝔽₂²`: `A = span{e₁}`, `B = span{e₂}`: `rel A B = 2 − 1 = 1`; `rel A A = 0`; for `C = span{e₁+e₂}`, `rel A C = 1`, `rel B C = 1`, `rel A B = 1 ≤ 1+1`.

**Counterexample.** Modularity of `val` is essential, and strictness (`a < b ⇒ val a < val b`) is what forces the lattice itself to be modular
(source: `isModularLattice_of_valuation`). On the pentagon `N₅` a strictly monotone valuation cannot satisfy the modular identity.
For a merely monotone `val` without the identity, `val(a∨b) − val b` and `val a − val(a∧b)` can differ, and the triangle inequality can fail.
(A concrete small `val` on `N₅` is not yet computed; recorded as an exercise.) Note that `Lattice.Valued` does not assume strictness;
it is not needed for the laws proved so far.

**Constructivity.** ℕ-valued, so the whole development is arithmetic on naturals: no real numbers, no completeness, no choice.
The source work uses real-valued valuations and analytic completeness; those are not needed for the finite theory.

**Connections.** In a finite abelian group, `rel A B = log |A+B|/|B|`. For vector spaces over `𝔽_q` it is `dim` (additive cost).
The directed triangle inequality is the ordinary triangle inequality for the "leakage" `a ↦ b ↦ c`.
Categorically, a morphism with a certified cost is a monotone map with `rel(f a, f b) ≤ rel(a,b)` (open; the source has this as `rel_map_le`).

**Pseudometric versus metric. [checked]** `dist` is a pseudometric: `dist-self`, `dist-comm`, `dist-triangle`. The zero valuation on the chain `(ℕ, max, min)` is a valuation with
`dist 0 1 = 0` although `0 ≠ 1` (`Lattice.MapsExample.dist-0-1`). Adding *strictness* (`a ≤ b`, `val a = val b ⇒ a ≈ b`; `Lattice.Valued.Strict`) gives `rel a b = 0 ⇒ a ≤ b`
and `dist a b = 0 ⇒ a ≈ b` (`rel-zero⇒≤`, `dist-zero⇒≈`); `val-cong` (equal elements have equal valuation) is proved, not assumed.

**Second instance (`Lattice.ExponentVectors`).** Exponent vectors `Fin k → ℕ` with pointwise order, max and min, valued by the sum of the entries
(the divisor lattice of a number with `k` prime factors). Example (`Lattice.ExponentVectorsExample`, by `refl`): `12 = (2,1)` and `18 = (1,2)` over the primes `(2,3)`;
`lcm = 36`, `rel 12 18 = total(2,2) ∸ total(1,2) = 1`, `rel 18 12 = 1`, `dist = 2`. This is the factorization metric on divisors.
*Caution.* The valuation is the **exponent sum**, not the size of the index: `2` and `101` both have exponent sum 1 but indices 2 and 101. `rel` here counts prime factors with multiplicity;
for the actual multiplicative index of finite subgroups use the cardinality ratio (`|A||B| = |A+B||A∩B|`), whose directed triangle inequality is an inequality of integers, not of exponent sums.

**Reuse.** Only `Data.Nat` and stdlib order-theoretic lattices.

**Provenance.** `ValuedLattice`, `rel`, `rel_eq_val_sup_sub`, `rel_triangle`, `rel_sup_le` in `alpoge-lean-deobfuscated`
(`Edition/P/Auxiliary/V/ValuedModularLatticesAndCompleteness.lean`, reading edition at revision `d64325de`; navigation aid only,
original not yet traced to the verified MIT archive).

---

## 5. Maps between valued lattices
*Agda: `Lattice.Maps`, `Lattice.MapsExample`, `Lattice.ApproxLift`, `Lattice.ApproxLiftExample`.*

**Motivation.** A comparison step between two geometries (a base change, an image, a lift) should not increase the relative size `rel`. Which maps do that, and what survives when
the map is only approximately length-preserving?

**5.1 Contraction. [checked]** A monotone map need not contract: on the chain `ℕ` with `val = id`, `n ↦ n + n` is monotone and doubles every gap (`Lattice.MapsExample.not-gap-contraction`).
The correct hypothesis is *gap contraction*: `x ≤ y ⇒ val′(f y) ∸ val′(f x) ≤ val y ∸ val x`. For monotone `f` it is **equivalent** to contraction of `rel` on all pairs
(`gap⇒contraction`, `contraction⇒gap` in `Lattice.Maps`). Proof of `⇒`: `f(a∧b) ≤ f a ∧ f b`, so `rel′(f a, f b) = val′ f a ∸ val′(f a ∧ f b) ≤ val′ f a ∸ val′ f(a∧b) ≤ val a ∸ val(a∧b) = rel a b`.
Maps preserving `val` (the source's `rel_map_le`) are the special case with equal gaps. *Provenance:* `rel_map_le` in the reading edition assumes `val (f a) = val a`; the equivalence above is our reconstruction.
**[open]** Image and preimage of a linear map as gap contractions: for `U ⊆ V`, `V/U → f(V)/f(U)` is surjective, and `f⁻¹(V)/f⁻¹(U) → V/U` is injective; needs finite-subspace dimensions.
**[open]** Costed version `gap ≤ c·gap + e` with composition `(c₂c₁, c₂e₁+e₂)`.

**5.2 Approximate lifts. [checked]** Let `B ≤ M`, `f` monotone, meet-preserving on `[B, M]`, with `v′(f S) + v B = v S + r S`, `r S ≤ η` (additive form of `v′(f S) = v S − v B + r S`). Then
- `rel′(f S, f T) + r(S∧T) = rel(S,T) + r(S)` (`rel-distortion`), so the distortion is at most `η` in each direction (`rel-distortion-≤`), not `2η`;
- `v′ f(S∨T) + r S + r T = v′(f S ∨ f T) + r(S∨T) + r(S∧T)` (`join-defect`), so `0 ≤ v′ f(S∨T) − v′(f S ∨ f T) ≤ 2η` (`join-defect-≤`);
- if `η = 0` and `v′` is strict, `f` preserves joins (`join-exact`).
**Example.** Source: subsets of `{a,b}` (exponent vectors with entries ≤ 1). Target: subsets of `{a,b,c}`. `f(x₀,x₁) = (x₀, x₁, min x₀ x₁)`: `c` is added exactly when both `a` and `b` are present.
`f` is monotone and preserves meets, with `r S = min x₀ x₁ ≤ η = 1` (`Lattice.ApproxLiftExample.lift-approx`). But `f{a} ∨ f{b} = {a,b}` has valuation 2 while `f({a} ∨ {b}) = {a,b,c}` has valuation 3 (`join-of-lifts`, `lift-of-join`):
meets are exact, joins are off by exactly one.
**Constructivity.** ℕ-valued lengths with additive witnesses; no truncated subtraction in the hypotheses, no analysis.
**Provenance.** Lattice bookkeeping extracted from `lift_length_bounds` (RationalAbc/LocalEstimate/LiftLength.lean) and the interval-lift lemmas of `IntervalSubmodulesAndFiltrations.lean`
(reading edition, revision `a642af06`; navigation aid, original not traced). This is a finite reconstruction of the lattice step only; it is not the source's arithmetic estimate and does not prove the elimination or prime-selection inputs.
**[open]** The variant where the points below the ceiling need not lie above `B` (`S ∧ B`); composition of distortion bounds.

---

## 5b. Intervals and submodularity

**5b.1 Second isomorphism theorem. [checked]** (`Lattice.Interval`) In a lattice with a strict modular valuation, for any `x, y` the maps `z ↦ z ∨ x` on `[x∧y, y]` and `w ↦ w ∧ y` on `[x, x∨y]` are mutually inverse
(`up-down`, `down-up`) and preserve relative valuation in the balanced form `val(z′∨x) + val z = val(z∨x) + val z′` (`up-gap`). The inverse laws use no lattice modularity axiom: equality is forced by
`a ≤ b ∧ val a = val b ⇒ a ≈ b` together with the modular identity of the valuation. So a strict modular valuation makes the lattice modular on these intervals.
For subgroups `A, B` this is `B/(A∩B) ≅ (A+B)/A`; for subspaces it is `dim` of the quotient. Reference: Birkhoff, *Lattice Theory*, Ch. I §7.

**5b.2 Exact defect. [checked]** (`Lattice.Submodular`) For fixed `a` put `u = a∧x`, `w = a∧y`. Modularity of `u, w` gives `val(u∨w) + val(a∧x∧y) = val u + val w`, and `u∨w ≤ a∧(x∨y)`. The defect
`δ = val(a∧(x∨y)) − val(u∨w) ≥ 0` satisfies `val(a∧x) + val(a∧y) + δ = val(a∧(x∧y)) + val(a∧(x∨y))` (`defect-identity`).
Hence `x ↦ val(a∧x)` is supermodular, the directed gap `rel a x = val a − val(a∧x)` is submodular in `x`, `rel x a` is submodular (join with `a`), and so is `dist a`. Sums and natural multiples of submodular functions are submodular.
*Example (`Lattice.M3Example`, checked by `refl`).* The three lines `A, B, C` of `F₂²` with `dim`: for `a = C, x = A, y = B` the defect is 1, and the symmetric distance has slack 2 (1 on the meet side, 1 on the join side).
**[open]** The general subspace lattice of `F^n` (meet/join from kernel and stack ranks) and its contraction under linear images and preimages.

## 5c. Canonical extremal minimizers

**5c.1 [checked]** (`Optimize.Extremal`) Let `f : L → ℕ` be submodular with minimum `m`. If `f x = f y = m` then `f(x∧y) + f(x∨y) ≤ 2m` while each term is `≥ m`, so both equal `m`: minimizers form a sublattice.
Given a list containing all minimizers, the join of the list is the *greatest* minimizer and the meet the *least*. Both are characterized by universal properties (`Greatest`, `Least`), hence unique up to `≈` and independent of enumeration order.
The producer is a list scan (`argmin`, then `minimizers`); the minimum is computed first, so no tied prefix minimizers are joined early. `greatest-of-cover` needs only a proof `Optimum m`, one minimizer and the cover, not the scan.
A lattice automorphism preserving `f` carries the greatest (least) minimizer to the greatest (least) minimizer (`greatest-equivariant`, `least-equivariant`).
*Example (`Optimize.M3Orbit`).* On the three lines of `F₂²`, `Φ(x) = Σ_ℓ dist(ℓ,x)` has `Φ(0) = Φ(T) = 3`, `Φ(ℓ) = 4`. The scan returns minimum 3, greatest minimizer `T`, least `0` (by `refl`); both are fixed by permuting the lines.
**[open]** The bound `m·dist(w,a) ≤ 2r(m−1)` for an almost-invariant orbit needs the orbit-diameter hypothesis and a counting argument that is not formalized here; it is not a port of the weaker statement in the Lean source.

## 6. Positive primitive presentations

**6.1 Kernel restriction. [checked]** Let `R : m×n`, `S : s×n` over a finite field. A vector with `R x = 0` is `K_R y` with `y = Coord_R x`
(kernel generators and coordinates, `LinearAlgebra.KernelBasis`), and `S x = (S K_R) y`. So the solutions of the stacked system `[R; S] x = 0`
are parametrized by the kernel of `S·K_R`: with `K′, D′` the generators and coordinates of `S·K_R`, the pair `E = K_R K′`, `D = D′ Coord_R` satisfies
`[R;S]·E = 0`, `D·E = I`, `E·D x = x` on the kernel. Existing `kernel-nullity` then gives `nullity [R;S] = nullity (S K_R)`
(`Presentation.KernelRestriction.stack-nullity`) and, by rank–nullity, `rank [R;S] = rank R + rank (S K_R)` (`rank-stack`).
Meaning (`gap-rank`: `rank (S K_R) + nullity [R;S] = nullity R`): `rank (S K_R) = rank [R;S] − rank R` is the dimension of the image `S(ker R)`, the set defined by the pp formula `∃x. R x = 0 ∧ S x = z`.
No kernel elements are enumerated and the argument uses no new solver. **6.2 Annihilator duality. [checked]** (`Presentation.Duality`) With `M = S K_R` and `N` the kernel generators of `Mᵀ`: `z ∈ S(ker R) ⇔ Nᵀ z = 0`. So the image has a kernel presentation `Nᵀ`. Proof: apply `Factorization.alternative` to `Mᵀ` and `z`. Either `z = M F` and `x = K_R F` is a witness, or some `v` has `Mᵀ v = 0`, `z·v ≠ 0`; but `v = N c` by `generators-span`, so `z·v = (Nᵀ z)·c = 0`. Conversely `Nᵀ M = (Mᵀ N)ᵀ = 0`.
**6.3 Join and dimension modularity. [checked]** (`Presentation.Join`, `Presentation.JoinDimension`, `Presentation.Image`) For `A = ker R`, `B = ker S` let `J = [K_R | K_S]` (columns concatenated). The annihilator of `J` presents `A + B`:
`v ∈ A + B ⇔ v = u + w, u ∈ A, w ∈ B`, it contains `A` and `B`, and lies inside every `C` containing both (`join-elim`, `join-intro`, `join-upperˡʳ`, `join-least`).
`nullity [R;S] = nullity J` (`nullity-cat`: the kernel of `J` is parametrized by `ker R ∩ ker S` through `x ↦ (Coord_R x, −Coord_S x)`), and `dim (A+B) = rank J` (`nullity-annihilator`). Rank–nullity for `J` gives
`dim(A+B) + dim(A∩B) = dim A + dim B` (`modular-nullity`) — the valuation identity of Chapter 4 for the kernel-presented lattice.

**6.4 The subspace lattice. [checked]** (`Presentation.Subspace`, `Presentation.RankZero`) A subspace of Fⁿ is a constraint matrix `R` (any number of rows) denoting `ker R`. Order is inclusion of kernels, meet is `stack`, join is the annihilator of `[K_R | K_S]` (§6.3). Dimension `= nullity` is a valuation (`dimension`, using `nullity-mono` and `modular-nullity`). It is strict (`strict`): if `ker R ⊆ ker S` and the nullities agree, `gap-rank` gives `rank (R K_S) = 0`; a rank-0 matrix is zero (`rank-zero`: elimination without pivots yields only free steps), so `R` kills every `K_S y`. Hence all of Chapters 4, 5b, 5c and 7 (interval isomorphisms, submodularity, extremal subspaces, Harder–Narasimhan series) apply to subspaces.

Hence the two descriptions of a subspace (kernel of a matrix; image of a matrix) are interconvertible, which is the basis for the join in the kernel-presented subspace lattice (**[open]**).

## 7. Harder–Narasimhan series

**Setting.** A lattice with strict rank `ρ = val` (Chapter 4) and an integer degree `D` that is supermodular: `D x + D y ≤ D(x∧y) + D(x∨y)`. For `a < c` the slope is `μ(a,c) = (D c − D a)/(ρ c − ρ a)`. Slopes are compared by cross multiplication, so there is no division.
An interval `[a,c]` is *semistable* if `μ(a,x) ≤ μ(a,c)` for all `a < x ≤ c`. An *HN series* is a chain `a = a₀ < a₁ < … ≈ b` whose steps are semistable with strictly decreasing slopes.

**7.1 Why the maximal slope has a greatest subobject. [checked]** (`HN.Slope`) Fix a slope `p/q` with `q ≥ 0` and put `G(x) = q(D x − D a) − p(ρ x − ρ a)`. Because `ρ` is modular and `D` supermodular, `G` is supermodular (`G-super`).
If `p/q` is the maximal slope on `[a,b]` then `G ≤ 0` there. Two subobjects attaining it have `G = 0`; `G(c∧c′) + G(c∨c′) ≥ 0` with both terms `≤ 0` forces both to be 0, so attainers are closed under meet and join (`attain-∧∨`).
An attainer `c` of greatest rank therefore dominates every attainer: `c ∨ c′` attains, has rank `≤ ρ c`, so `c ∨ c′ ≈ c` by strictness (`greatest-dominates`). No list of all ties is needed.

**7.2 Series from a producer. [checked]** (`HN.Series`) A *producer* returns, for each `a < b`, a greatest maximal-slope subobject of `[a,b]` (`GMS`). The recursion `hn` takes that subobject, emits the semistable interval and recurses on the rank gap `ρ b − ρ(top)`, which strictly decreases.
Slopes decrease because a later step `d` with `μ(c,d) ≥ μ(a,c)` would have `G(d) ≥ 0`, hence attain the maximum, hence satisfy `d ≤ c` — contradicting `c < d` (`next-ok`). Finite height alone gives no producer; the producer is an explicit input.

**7.3 A finite producer. [checked]** (`HN.FiniteProducer`) Given a list containing every element (up to ≈) and decidable `≤`, a single pass keeps the best candidate for the key (slope, rank), compared lexicographically. Slopes are unnormalised rationals, whose order is cross multiplication, so `G ≤ 0` is exactly “slope ≤ best slope”.

**Example (F₂², checked by `refl`).** Weights `(3/5,1/5,1/5)` on the three lines, scaled by 5: `D(0)=0, D(A)=3, D(B)=D(C)=1, D(T)=5`. Slopes from 0: `A` 3, `B,C` 1, `T` 5/2. The scan returns breakpoints `A, T` (`HN.M3Example`): grades 3/5 on `A` and 2/5 on `T/A`.
Equal weights (`D(line)=1, D(T)=3`): the scan returns `T` alone, one semistable step of grade 1/2 (`HN.M3EqualExample`). Both match the finite experiments in the Cornut study.

**Provenance.** The structure follows TauCeti `Order/HarderNarasimhan/Basic.lean` (`slope_sup_eq`, `DegreeMaxAttained.exists_isMaxDestabilizing`, `DegreeMaxAttained.exists_isHNSeries`; revision `ad6103861cb942a2d428fa5809705027a3c65a73`), reproved here with integer cross multiplication and an explicit producer instead of classical choice.
**7.4 Dominance and uniqueness. [checked]** (`HN.Uniqueness`) Let a series from a have first step `[a,m]` with slope λ = dg/rk and later slopes below λ. Then every x in `[a,b]` has slope(a,x) ≤ λ, with equality only for x ≤ m. Proof by induction on the series: write `G = G a dg rk`, `w = x∧m`, `y = x∨m`. Supermodularity of D and modularity of ρ give `G(x) + G(m) ≤ G(w) + G(y)` and `G(m) = 0`. Semistability of `[a,m]` gives `G(w) ≤ 0`. For `G(y)` use that `G a` coincides with `G m` above m (`G-shift`) and the induction hypothesis for the rest of the series: `G(y) < 0` unless `y ≈ m`. Hence `G(x) ≤ 0`, and `G(x) = 0` forces `y ≈ m`, i.e. `x ≤ m` (`Step.bound`, `Step.greatest`). Weakening λ to the predecessor slope p/q by cross multiplication gives the bound `Ok p q a b` for every HN series (`hn-ok`). Two HN series of `[a,b]` from ≈-equal bases have ≈-equal first breakpoints: each first step is a maximal-slope element for the other, so their slopes agree, and each attains the other's maximum, hence lies below it (`first-≈`). Recursion gives pointwise ≈-equal breakpoints (`uniq`). This replaces the chain projection `u_i = ρ(x∧c_i) − ρ(x∧c_{i−1})` of Cornut §6.3 by induction on the series; the equality case is what Cornut §6.4 uses for the threshold maximizers.

**7.5 Covers and weighted degrees. [checked]** (`HN.Covers`, `HN.WeightedDegree`) A rank-one step `a ⋖ m` is semistable: by strictness the interval contains only a and m up to ≈, and G vanishes at both. The weighted meet degree `D_μ(x) = Σ_b w_b·val(x∧b)` is supermodular for any list of weighted elements and non-negative weights, because `x ↦ val(x∧b)` is. With μ uniform on an orbit this is the degree of the Polishchuk–Ryan loss.

**7.6 HN on subspaces of F₂². [checked]** (`Presentation.F2Example`) The kernel-presented subspace lattice with the weighted degree `3·dim(x∧A) + dim(x∧B) + dim(x∧C)` (A, B, C the lines ⟨(1,0)⟩, ⟨(0,1)⟩, ⟨(1,1)⟩) has the HN series `0 ⊂ A ⊂ F₂²` of slopes 3 > 2. Inclusions are decided by computing `factor?` (`Presentation.Subspace._≤?_`); dimensions and degrees by evaluating elimination.

**7.7 Threshold maximizers. [checked]** (`HN.Threshold`, `HN.ThresholdArith`) For t = P/Q put `G a P Q x = Q(D x − D a) − P(ρ x − ρ a)`, so maximizing `G a P Q` on `[a,b]` maximizes `D − tρ`. For an HN series from a, induction on the series gives both extreme maximizers:
- `greatest`: if the first step has slope ≥ t, lift the greatest maximizer H of the rest. For y put `u = y∨m`. Supermodularity and `G a (y∧m) ≤ G a m` (the step has slope ≥ t, `Step.incr≤`) give `G a y ≤ G a u = G a m + G m u ≤ G a H`. If y is a maximizer then `G m u = G m H`, so `y ≤ u ≤ H`. If the step has slope < t, a itself is the greatest maximizer (`decr≤`, `decr<` and strictness).
- `least`: if the first step has slope > t, lift the least maximizer, using `G a (y∧m) < G a m` unless `y∧m ≈ m` (`incr<`), so every maximizer lies above m. If the slope is ≤ t, a is the least maximizer.
The two coincide unless t equals a step slope, which is the jump from `H(t)` to `H(t+)`. The slope comparisons are cross multiplications (`le-bound`, `ge-increment`).

**7.8 Joint-grade matrix. [checked]** (`Lattice.JointGrade`, example in `Presentation.F2Example`) For ascending chains `Aᵢ`, `Bⱼ` put `rᵢⱼ = val(Aᵢ∧Bⱼ)` and, for the cell above `(i,j)`, `X = Aᵢ∧Bⱼ₊₁`, `Y = Aᵢ₊₁∧Bⱼ`, `Z = Aᵢ₊₁∧Bⱼ₊₁`, `mᵢⱼ = rel Z (X∨Y)`. Since `X∨Y ≤ Z` this is a true difference, so `mᵢⱼ ≥ 0` needs no truncated subtraction. Modularity on `X, Y` (with `X∧Y = Aᵢ∧Bⱼ`) gives `mᵢⱼ + rᵢ,ⱼ₊₁ + rᵢ₊₁,ⱼ = rᵢ₊₁,ⱼ₊₁ + rᵢⱼ`. Telescoping gives `Σ_{i<p,j<q} mᵢⱼ + r p 0 + r 0 q = r p q + r 0 0` (`reconstruct`), and a table is determined by its rectangular sums by inclusion–exclusion (`unique`, `joint-unique`). For the chains `0⊂⟨(1,0)⟩⊂F₂²` and `0⊂⟨(0,1)⟩⊂F₂²` the table is the swap permutation, total mass 2 (checked by `refl`).

**7.9 Chainwise bound. [checked]** (`HN.Chainwise`) For an HN series with steps `(dᵢ, rᵢ)` and `x ∈ [a,b]` let `u₁(x) = ρ(x∧m) − ρ a` and let later increments be those of `x∨m` for the rest. Then `Σ uᵢ = ρ x − ρ a` (`mass-total`, modularity) and `N(D x − D a) ≤ Σ (N/rᵢ) dᵢ uᵢ(x)` with `N = Π rᵢ` (`chainwise`), i.e. `D x − D a ≤ Σ λᵢ uᵢ` with the denominator cleared. Proof: supermodularity gives `D x − D a ≤ (D(x∧m) − D a) + (D(x∨m) − D m)`; semistability of `[a,m]` bounds the first term and induction the second. By the modular law `(x∨m)∧c = (x∧c)∨m` for `m ≤ c`, the recursive increments equal `ρ(x∧cᵢ) − ρ(x∧cᵢ₋₁)`; this identification is not yet proved.

**7.10 Objective gap. [checked]** (`Lattice.ModularLaw`, `HN.Flag`, `Lattice.Polarization`, `Finite.Abel`, `HN.Objective`) Let H be an HN series with integer grades `hᵢ = (N/rᵢ)dᵢ` (the slopes scaled by `N = Π rᵢ`) and F an ascending flag `a ≈ F₀ ≤ … ≤ F_n ≈ b` with grades `gⱼ` not increasing.
- *Modular law.* In a strictly valued lattice, `m ≤ c` implies `(x∨m)∧c ≈ m∨(x∧c)` (`modular-law`; both sides have valuation `val m + val(x∧c) − val(x∧m)`, and `≤` holds by lattice laws). It identifies the recursive increments of `HN.Chainwise` with `ρ(x∧cᵢ) − ρ(x∧cᵢ₋₁)` (`wsum≡wsumC`).
- *Marginals and polarization.* The table `mᵢⱼ` of §7.8 has row sums `rank(cᵢ₊₁/cᵢ)` and column sums `rank(Fⱼ₊₁/Fⱼ)` (`row-marginal`, `col-marginal`). With `pair = Σ mᵢⱼ hᵢ gⱼ`, `D2 = Σ mᵢⱼ (hᵢ − gⱼ)²` one gets `D2 = norm²(H) + norm²(F) − 2·pair` (`polarization`).
- *Pairing dominates degree.* Column sums give `Σᵢ mᵢⱼ hᵢ = W(Fⱼ₊₁) − W(Fⱼ)` where `W(x) = Σᵢ hᵢ uᵢ(x)`. The defect `E = W − N(D − D a)` is `≥ 0` inside `[a,b]` (chainwise bound) and `0` at both ends (exactness of the slopes, `W-top`). Summation by parts gives `pair − ID(F) = Σⱼ gⱼ (E(Fⱼ₊₁) − E(Fⱼ)) = Σₖ (gₖ₋₁ − gₖ) E(Fₖ) ≥ 0` where `ID(F) = Σⱼ gⱼ N (D Fⱼ₊₁ − D Fⱼ)` (`pair-ge-ID`, `Finite.Abel.abel`).
- *Result.* With `J(F) = norm²(F) − 2·ID(F)` and `ID(H) = norm²(H)` (`ID-HN`): `J(F) − J(H) = D2(H,F) + 2(pair − ID(F)) ≥ D2(H,F)` (`J-gap`, `objective-gap`). Integer grades are exact; rational grades follow by scaling degree and grades by a common positive denominator, which multiplies both sides by its square (not formalized).
- *Example* (`Presentation.F2Example`, by `refl`). H = `0 ⊂ A ⊂ F₂²` with grades 3, 2; F = `0 ⊂ B ⊂ F₂²` with grades 1, −1: `pair = −1`, `ID(F) = −3`, `D2 = 17`, `J(F) − J(H) = 8 − (−13) = 21 = 17 + 2·2`.
Metric triangle inequalities, CAT(0) geometry and optimization libraries are not used. Sources: Cornut §6.3–6.4; Alpöge `Filtrations/J/JointPairingSuperadditivity.lean` (`pairing_eq_integrated_degree`).

**[open]** Normalization of flags (equal adjacent grades), the weighted-orbit corollary, rational-grade scaling, tests with a constant central filtration and zero-dimensional intervals.

## Open questions
1. Is `Factor` with a determinantal argument enough to give `lower-bound` over every nonzero commutative ring, avoiding finite fields?
2. Direct-sum restriction witnesses (`S ⊕ T`): which zero-padding conventions make `Restricts` a semiring-ordered preorder, and what is the correct statement at arity 0 and 1?
3. Is the `rel` distance on the subgroup lattice of `ℤ/n` equal to the prime-factorization metric on divisors, `Σ_p |v_p(a) − v_p(b)|`? On exponent vectors this holds termwise (`Lattice.ExponentVectors`); the identification of exponent vectors with the subgroup lattice of `ℤ/n` (via `NumberTheory.Valuation` prime-power factorizations) is not formalized.
4. Can the cut-rank formula for subgroup indicators be proved without enumerating coset representatives, using only `rel` from Chapter 4 and the equality tensor of Chapter 3?

## 8. Arithmetic profiles of diagonal matrices

**Problem.** Over a discrete valuation ring with uniformizer π, a diagonal matrix `diag(π^a₁, …, π^aₙ)` is described up to Smith equivalence by its exponent list `a`. Which diagonal matrices can be obtained from copies of another one by deleting rows and scaling a leg, and how do these profiles behave under direct sum and tensor product?

**Two numbers.** Modulo π^k the image of `diag(π^a)` is `⊕ π^min(aᵢ,k)R/π^kR`. It needs `C_a(k) = #{i | aᵢ < k}` generators (`Arithmetic.Profile.cum`) and has length `Σᵢ max(k−aᵢ,0)` (`excess`); for residue field size q the image has q^length elements (the general DVR statement remains open). The length is the running sum of the counts: `excess a (k+1) = excess a k + C_a(k+1)` (`excess-suc`). Both numbers add under direct sum (list append; `cum-++`, `excess-++`).

<a id="counting-integer-matrix-images-checked"></a>

**Counting integer matrix images [checked].** Consider (x,y) ↦ (x,4y). Modulo 4 the second output is always zero, so there are four outputs. Modulo 8 the second output is 0 or 4, giving sixteen outputs. Both pivots now contribute a factor of two to the growth.

For any rectangular integer matrix A, fix a prime p and let a list the valuations of the nonzero Smith pivots. Then the image modulo p^k has exactly p^(`excess a k`) elements. [`smith-image`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithImage.agda) gives an input for each index, proves that every output occurs and proves that different indices give different outputs modulo p^k.

Why does this count work? For a pivot d of valuation e, p^k divides d(x−y) precisely when p^max(k−e,0) divides x−y. Take the remainder of x modulo this smaller power as its index. Pair the indices across pivots. Zero rows and unused input coordinates introduce no new output choices. If UAV is the Smith form, multiply the chosen inputs by V. Invertibility of U preserves and reflects equality of outputs modulo p^k.

Combining this count with `excess-suc`, `precision-step` gives the growth factor p^(`cum a (k+1)`) from precision k to k+1. This proves the arithmetic count behind [Feng, Corollary 17.2](https://arxiv.org/abs/2612.21913v1). The prediction interpretation also requires the model of Proposition 17.1.

**How many inputs give the same output?** Fix an input X to an n-column matrix A. Its fibre consists of all input classes Y with AY ≡ AX modulo p^k. For a pivot of valuation e, set h = p^max(k−e,0). The possible values of that input coordinate are x + ih, where x is the coordinate of X in the Smith basis and 0 ≤ i < p^min(e,k). These values are distinct modulo p^k because cancelling h reduces equality to congruence of the indices modulo p^min(e,k).

An unused column allows all p^k residues. Multiplying the counts and changing coordinates back gives p^(nk − `excess a k`) inputs per inhabited fibre ([`smith-fibre`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithFibre.agda)). For example, (x,y,z) ↦ (2x + 4y,0) modulo 8 has four outputs. Each has 2 choices of x for each of the 64 pairs (y,z), hence 128 inputs. The product 4 × 128 equals 8³, as `image-times-fibre` predicts.

**Which part of the fibre measures the defect?** Write r for the number of nonzero Smith pivots and D(k) for the sum of min(k,e) over their valuations. The previous example has r = 1 and D(3) = 1. Its 128 inputs per fibre split into a factor 2 from the pivot and a factor 64 from the two unused coordinates.

In general, each nonzero pivot contributes min(k,e) + max(k−e,0) = k. Summing gives D(k) + `excess a k` = rk. Thus the fibre size is p^D(k) times (p^k)^(n−r). [`At.fibre-by-defect`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithDefect.agda) proves this for any integral Smith certificate. At k = 1 the defect counts pivots divisible by p. Once k bounds the valuations it equals their sum. [`LocalIndex.stable-index`](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/SmithDefect.agda) identifies this sum with the prime valuation of the index of the image in its saturation.

### Why lattice indices need a kernel correction

Let A(x,y) = (2x,3y) and B(x,y) = 5y. The image of A has index 6 in ℤ². The images of B and BA have indices 5 and 15 in ℤ. Multiplying 6 by 5 overcounts by a factor of two. B forgets the first coordinate, so even and odd first coordinates become indistinguishable.

For the general argument, take homomorphisms R → S → T with S and T abelian. Write I for the first image, B for the second map and K for its kernel in S. Suppose we have finite lists of representatives, exactly one per class, for S/I, T/B(I) and T/B(S). Then

    [T : B(I)] · [K : K ∩ I] = [T : B(S)] · [S : I].

[Group.IndexSequence](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Group/IndexSequence.agda) constructs the two exact sequences

    0 → K/(K ∩ I) → S/I → B(S)/B(I) → 0
    0 → B(S)/B(I) → T/B(I) → T/B(S) → 0.

For the first kernel, Bx = B(Az) gives the representative x − Az in K. The second projection simply forgets the finer equivalence. To count the kernel, filter the middle representatives by whether their projection represents zero. Conversely, choose a lift for each class on the right. Each middle class is uniquely a kernel class times such a lift. Multiplying orders in both sequences gives the index identity.

At a prime p, taking the valuation of each index turns the product identity into [`Indices.length-law`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/IndexCorrection.agda). For the saturation application take S to be the saturation of I and T the saturation of B(S). Here saturation in a lattice means the elements with some positive multiple in the subgroup. These ambient groups and the three quotient enumerations are inputs. [The example](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/IndexCorrectionExample.agda) constructs the enumerations by Euclidean division and computes the correction index 2.

This proof works with group orders. The related module result is [Stacks Project, Lemma 10.52.3, additivity of length](https://stacks.math.columbia.edu/tag/00IV). The formalization defines local length as the valuation of the index and does not identify it with module length over a local ring.

### Computing the saturation from a matrix

For an integer matrix A, the saturation of its image consists of the integral columns Y for which dY = AX for some positive integer d. For example, t ↦ (2t,2t) has saturation generated by (1,1). A witness for (1,1) is d = 2 and X = 1.

[`Saturation.saturate`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/Saturation.agda) factors A = JF and produces P with PJ = I. Each nonzero Smith pivot gives one basis column of J. The corresponding pivot row goes into F. Undoing the Smith changes of coordinates preserves both equations. Every column W in the codomain of F has a positive multiple in its image, since multiplying by the product of the pivots clears all denominators. Thus JW lies in the saturation. Conversely, if dY = AX, then dJPY = JPAX = AX = dY. Cancelling d gives JPY = Y. These are the two directions of `Split.include` and `Split.recover`.

[`MatrixIndex.smith-order`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/MatrixIndex.agda) enumerates the quotient in these coordinates. For each nonzero pivot d, take one residue from 0 through d−1. The number of classes is the product of the nonzero pivots, with empty product 1. For a second basis J′ with retraction P′, the coordinate conversion is P′J. [`SaturationIndex.index-invariant`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SaturationIndex.agda) proves that the two enumerations have equal size.

For composable matrices A and B, [`MatrixCorrection.Compute`](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/MatrixCorrection.agda) factors A = JF and BJ = LG. The composite BA = L(GF) has the same saturation as BJ because both F and G admit positive multiples of every output. Applying the quotient construction to F, G and GF gives the correction without supplied representatives. `ratio-correct` justifies computing its size by exact division. [The matrix examples](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/MatrixCorrectionExample.agda) recover the factor 2 above and check the map (x,y) ↦ x−y on the diagonal line, where the whole line lies in the kernel.






**Domination.** `a ⊴[r] b` means `C_a(k) ≤ r·C_b(k)` for all k (`Arithmetic.Domination`). It is reflexive (r=1), composes with cost `r·s` (`⊴-trans`), is monotone in r, and is preserved by direct sums (`⊴-++`).

**Tensor products.** `diag(π^a) ⊗ diag(π^b) = diag(π^(aᵢ+bⱼ))`; the generator count convolves: `C_{a⊗b}(k) = Σ_{x∈a} C_b(k−x) = Σ_{y∈b} C_a(k−y)` (`Arithmetic.Tensor.cum-⊗`, `cum-⊗ˢ`), since `aᵢ+bⱼ < k` iff `bⱼ < k−aᵢ` iff `aᵢ < k−bⱼ`. Hence domination is preserved by ⊗ with cost `r·s` (`⊴-⊗`). Example: `diag(1,π) ⊗ diag(1,π²)` has exponents [0,2,1,3].

**Combinatorial restriction criterion.** A matching `a ⇝ bs` assigns each target exponent aᵢ a distinct source exponent b ≤ aᵢ (`Arithmetic.Matching`). A matching into r copies of b implies `a ⊴[r] b` (`⇝-⊴`): each aᵢ < k uses a distinct source below k. Conversely `a ⊴[r] b` gives a matching (`Arithmetic.HallGeneral.⊴-⇝′`, with the matched target allowed anywhere in the list, and `⇝′-cum` for the converse; `Arithmetic.Hall.⊴-⇝` is the version for ascending targets). The proof: match the smallest target a₀ with a source b ≤ a₀ (it exists because `C_a(a₀+1) ≥ 1`), remove both, and observe that domination persists (for k>a₀ both counts drop by one; for k≤a₀ the remaining targets contribute 0). This is Hall's condition for the nested neighbourhoods `{b | b ≤ aᵢ}`.

**Determinant budget.** For exponents aᵢ ≤ N the exponent sum is the sum of tail counts, `Σ aᵢ = Σ_{j<N} #{i | j < aᵢ}` (`Arithmetic.TailCount.sum-tails`). If supplied residue-space dimensions satisfy `#{i | j < aᵢ} ≤ d_j` for j<N, then `Σ aᵢ ≤ Σ_{j<N} d_j` (`budget`), so `|det D| = p^(Σ aᵢ)` divides `p^(Σ d_j)`. This is the finite shadow of TauCeti `Matrix.det_dvd_pow_sum_finrank_of_residue_bounds`; the matrix-level argument (Smith form, residue spaces) is not formalised. Example: `diag(1,p,p²)`, N=2, tails 2,1.

**Not proved.** That tensor restriction over a DVR is equivalent to matchings (the necessity needs a flattening and a minimal-generator bound over a chain ring).

## 9. Composition of linear relations and subgroup code-cut

**9.1 Eliminating the intermediate variable. [checked]** (`Presentation.Compose`) Let `R(x,y): Ax + By = 0` and `S(y,z): Cy + Dz = 0` over a finite field. Then `∃y. R ∧ S` iff `M y = v(x,z)` is solvable, with `M = [B; C]` and `v = [−Ax; −Dz]`. By image–annihilator duality (§6) this holds iff `N v = 0` for the certified left annihilator `N = annihilator M`. So the composite is presented by `Comp(x,z): N [−Ax; −Dz] = 0`. `project` maps a witness to `Comp`; `reconstruct` returns some witness from `Comp`. These give mutual implication of inhabitation, not an equivalence of witness types: witnesses over `(x,z)` form a torsor under `ker M`. No new elimination algorithm is used.

**9.2 Exact fibre. [checked]** (`Presentation.Fibre`) If `Comp(x,z)` holds, the witness count is `q^(nullity M)`; otherwise it is 0 (`contraction`): `Σ_y 1_R(x,y)·1_S(y,z) = q^nullity(M) · 1_Comp(x,z)` in ℕ. The nonempty case uses translation `y ↦ y − y₀` onto `ker M` (`LinearAlgebra.SolutionCount`). In characteristic p the factor `q^nullity(M)` is 0 when `nullity M > 0`, so the weighted composite can vanish while the composite relation is inhabited. **9.2a Associativity and parallel composition. [checked]** (`Relation.Witness`, `Relation.Multiplicity`) With witness-bearing composition `(R ⨾ S) x z = Σ y. R x y × S y z`, associativity, the unit laws for equality, and the interchange law `(R ⊗ S) ⨾ (R′ ⊗ S′) ≅ (R ⨾ R′) ⊗ (S ⨾ S′)` are explicit isomorphisms of witness types (reassociation of Σ). For Boolean tables, the witness count of a composite is the ℕ-matrix product of indicators, and `Ind (R ∥ S) = Ind R ⊗ Ind S` (Kronecker product), so multiplicities multiply. Interchange of counts is `Matrix.Kronecker.mixed-product`. **[open]** Nullity additivity for block-diagonal presentations.

**9.3 Subgroup code-cut. [checked]** (`Group.CodeCut`, `Finite.Partition`) A subgroup `C ≤ A × B` of finite abelian groups on `Fin a`, `Fin b` is difunctional: `(a,b), (a′,b), (a′,b′) ∈ C` give `(a,b′) = (a,b) − (a′,b) + (a′,b′) ∈ C`. For a class `k` with representative `(uₖ,vₖ) ∈ C`, `π x = k ⇔ (x − uₖ, 0) ∈ C` and `ρ y = k ⇔ (0, y − vₖ) ∈ C`, so the left and right fibres are translates of `K_A = {a | (a,0) ∈ C}` and `K_B`. Translation permutes the elements, hence each fibre has `|K_A|` (resp. `|K_B|`) elements. With `n` classes, `|X| = n|K_A|`, `|Y| = n|K_B|`, `|C| = n|K_A||K_B|`, and `n·|C| = |X|·|Y|` (`code-cut`). No quotient group is built. `Tensor.RelationRank` identifies `n` with the flattening rank of the indicator of `C` over any field. **9.4 Flattening rank of a subgroup. [checked]** (`Group.SubgroupRank`) For `C ≤ A × B` and any finite field `F`, the indicator tensor `1_C` of shape `[a,b]` has a factorization of length `n` (`rank-upper`), every factorization has length `≥ n` (`rank-lower`), and `n·|C| = |X|·|Y|` where `X, Y` are the projections of `C` (`code-cut`). So `rank 1_C = |X||Y|/|C|` over every field. The projection sizes are counted from the table of `C` (`any?`), not from class labels. Example (`Group.SubgroupRankExample`, by `refl`): `A = B = ℤ/4ℤ`, `C = {(x,y) | y = 2x}`, field `F₂`: `n = 2`, `|C| = 4`, `|X| = 4`, `|Y| = 2`. The group is not elementary abelian, so K_A = {0,2}, K_B = {0} differ in size.

## 10. Restriction of integer diagonal matrices

**10.1 Primitive kernel vectors. [checked]** (`Arithmetic.PrimitiveKernel`) A `t × s` integer matrix `B` with `t < s` has `x ∈ ℤ^s` with `Bx = 0` such that every common divisor of the coordinates divides 1. Proof: in Smith form `U B V = D` (`Integer.Smith.smith`), a diagonal `t × s` matrix has a zero column `j`; put `x = V e_j`. Then `Bx = U⁻¹ D e_j = 0`, and `V⁻¹ x = e_j`, so a common divisor of `x` divides the entry 1. Reference: Smith normal form over a principal ideal domain (Newman, *Integral Matrices*, Ch. II).

**10.2 Necessity. [checked]** (`Arithmetic.DiagonalNecessity.necessity`) Let `p ≥ 2` and `diag(p^aᵢ) = L · diag(p^bⱼ) · R` over ℤ. Then `#{i | aᵢ < k} ≤ #{j | bⱼ < k}` for every `k`. Let `I = {aᵢ<k}`, `J = {bⱼ<k}`, and suppose `|J| < |I|`. Take a primitive kernel vector `x` of `R|_{J×I}`. For `i ∈ I`, `p^aᵢ xᵢ = Σⱼ Lᵢⱼ p^bⱼ (Σ_{i'∈I} Rⱼᵢ' xᵢ')`. The inner sum is 0 for `j ∈ J`, and `p^k ∣ p^bⱼ` otherwise. So `p^k ∣ p^aᵢ xᵢ` with `aᵢ < k`, hence `p ∣ xᵢ` for all `i ∈ I`, contradicting primitivity. The argument needs no structure theory of modules over ℤ/p^k, and `p` need not be prime.

**10.3 Sufficiency. [checked]** (`Arithmetic.DiagonalSufficiency`) If `σ : Fin m → Fin n` is injective with `b(σ i) ≤ aᵢ`, then `L i j = [j = σ i] p^(aᵢ − bⱼ)` and `R j i = [σ i = j]` give `diag(p^a) = L · diag(p^b) · R`. A divisibility matching (`Arithmetic.HallGeneral._⇝′_`) supplies such a `σ` for lists. **10.4 Matching to injection. [checked]** (`Arithmetic.Positions`, `Arithmetic.MatchingInjection`) Induction on the certificate `use′ : b ≤ a → (as₁ ++ as₂) ⇝′ (S₁ ++ S₂) → (as₁ ++ a ∷ as₂) ⇝′ (S₁ ++ b ∷ S₂)`. With `KA = |as₁|`, `KB = |S₁|`, the new injection is `σ KA = KB` and `σ i = up KB (σ′ (down KA i))` otherwise, where `up k` skips position `k` and `down k` is its left inverse off `k`. These are the ℕ-position forms of `punchIn`/`punchOut`; they make `up (suc k) (suc j) ≡ suc (up k j)` hold by computation, which the `Fin` versions do not. `Assign as S` records the injection, its range bound and `S[σ i] ≤ as[i]`.
**10.5 Exact criterion. [checked]** (`Arithmetic.DiagonalCriterion`, `Arithmetic.DiagonalRestriction`) For an integer base `p ≥ 2` and exponent lists `as`, `S`: `∀k. cum as k ≤ cum S k` holds iff `diag(p^as) = L·diag(p^S)·R` for some integer `L`, `R`, iff `Restricts Δ(p^S) Δ(p^as)` for the order-2 diagonal tensors. Forward: `hall′`, then 10.4, then 10.3. Backward: 10.2. Copy cost: `as ⊴[r] S` iff `cum as k ≤ cum (rep r S) k`, since `cum (rep r S) k = r · cum S k`; so `Δ(p^as)` is a restriction of `r` block copies of `Δ(p^S)` exactly when `C_as(k) ≤ r·C_S(k)` for every `k`. Repeated exponents and empty lists need no separate treatment: lists carry multiplicities, and `[]` is dominated by everything. This is a theorem for integer bases, not for general discrete valuation rings.
**10.6 Higher order. [checked]** (`Arithmetic.DiagonalTensor`) Let `Δ_d(p^b)` have shape `n^(d+1)` with entry `p^(bⱼ)` at `(j,…,j)`, written `p^(bⱼ)·E_j` with `E_j(k,ks) = [k=j]·E_j(ks)`. The local law `act (A ∷ As) E_j (i,is) = A i j · act As E_j is` (a consequence of `act-scale`) reduces everything to one leg. *Necessity* (order ≥ 2): evaluating a restriction at `(i,i′,…,i′)` gives `diag(p^a) = A·diag(p^b)·R` with `R j i′ = act As E_j (i′,…,i′)`, which is flattening across the cut `1 | rest` followed by restriction to the diagonal columns, so 10.2 applies. *Sufficiency*: use `L` on the first leg and `Rᵀ` on every other leg; since `R j i = [σ i = j]` and `σ` is injective, the product of the columns `σ i` of `Rᵀ` along `(i₁,…,i_d)` is `E_i`, and only `j = σ i` survives in the sum. Hence `∀k. cum as k ≤ cum S k` iff `Δ_d(p^S)` restricts to `Δ_d(p^as)`, for every order ≥ 2 and integer `p ≥ 2` (order 1 needs only sufficiency, which also holds). Copy cost: `Δ_d(p^(r copies of S))` restricts to `Δ_d(p^as)` iff `as ⊴[r] S`.

## 11. Determinant budget from residue bounds

**11.1 Residue transport. [checked]** (`Arithmetic.SmithResidue`) Let `U A V = D` be the Smith certificate of a square integer matrix (`Integer.Smith.smith`; `D` is diagonal, `diagonal`). The columns `wᵢ = V eᵢ` satisfy `A wᵢ = dᵢ · (column i of U⁻¹)` and are independent modulo `p`, because `V` has an integral inverse. So for every modulus `q`, `{wᵢ | q ∣ dᵢ}` is an independent family inside the locus `{w | A w ≡ 0 mod q}`. If that locus contains no independent family of more than `δ` vectors (`Bound`), then `#{i | q ∣ dᵢ} ≤ δ` (`tail-bound`).

**11.2 Budget. [checked]** (`Arithmetic.DeterminantBudget.budget`) Let exponents satisfy `b^aᵢ ∣ dᵢ` and `aᵢ ≤ N`, and let the locus for `q = b^(j+1)` bound independent families by `δⱼ` for `j < N`. Then `Σᵢ aᵢ ≤ Σ_{j<N} δⱼ`. The proof writes `Σᵢ aᵢ = Σ_{j<N} #{i | j < aᵢ}` (`Arithmetic.TailCount`) and bounds the `j`-th tail by `#{i | b^(j+1) ∣ dᵢ}`. With `aᵢ` the exact exponent of `b` in `dᵢ`, the left side is the exponent of `b` in `∏ dᵢ = ± det A`. This is the finite-matrix counterpart of TauCeti `Matrix.det_dvd_pow_sum_finrank_of_residue_bounds` (`SmithNormalForm/ResidueBounds.lean`), specialized to ℤ with an explicit Smith certificate. The budget is stated for any lower bounds `aᵢ` with `b^aᵢ ∣ dᵢ`; §11.3 supplies exact valuations.

**11.3 Determinant and valuation. [checked]** (`Arithmetic.SmithDeterminant`, `Arithmetic.SmithValuation`) An integer matrix with an integral inverse has determinant ±1 (`det-unit`: `x·y = 1` forces `x = ±1`). From `U A V = D`, multiplicativity (`Matrix.Determinant.det-mul`) and the triangular formula (`Matrix.Determinant.Triangular.upper`) give `det U · det A · det V = ∏ dᵢ`, hence `det A = ± ∏ dᵢ` (`det-smith`). For a prime `p` and `det A ≠ 0`, every `dᵢ ≠ 0` and `NumberTheory.Valuation.multiply` (Euclid's lemma) gives a factorization of `|det A|` with exponent `Σᵢ v_p(dᵢ)` (`valuation-det`). For a composite base only the divisibility `b^(Σ aᵢ) ∣ ∏ dᵢ` survives, which is all `budget` uses. `det A = 0` is excluded: some `dᵢ = 0`. Combined (`Arithmetic.SmithBudget.valuation-budget`): `v_p(det A) ≤ Σ_{j<N} δⱼ`. Because the unit part of `|det A|` need not be 1, this bounds the p-part, not `det A ∣ p^(Σ δⱼ)`. Example (`Arithmetic.SmithValuationExample`): the Smith diagonal of `[[2,4,4],[-6,6,12],[10,-4,-16]]` is computed as `(2, 6, 12)`, `v₂ = (1, 1, 2)`, `|det| = 144`, `v₂(144) = 4`. The example evaluates `diag`, `factorize` and `det` separately; evaluating `valuation-det` itself exceeds 250 s (see `SLOWNESS.md`).

**11.4 Row divisibility. [checked]** (`Arithmetic.DeterminantRowPower`) If `b^eᵢ` divides every entry of row `i`, then `b^(Σ eᵢ) ∣ det M`: write `M i j = b^eᵢ · N i j` and apply `det-row-scale`. This bounds the exponent from above for the matrix itself, while `budget` bounds it from the Smith exponents. **[open]** The weighted-degree variant for polynomial entries (`degree Mᵢⱼ + rᵢ ≤ γ + cⱼ`).

## 12. Weighted kernels

**12.1 Cutoff. [checked]** (`Arithmetic.WeightedCutoff`) Columns `a` and rows `c` carry weights `σ a`, `τ c ≤ W`. Let `ω` be nonincreasing on `[0,W]`; `ω t = r^t s^(W−t)` with `r ≤ s` is the weight `x^t` scaled by `s^W` for `x = r/s` (`geometric-anti`). The layer-cake identity `ω(x) = ω(W) + Σ_{t<W} [x ≤ t](ω t − ω(t+1))` gives `Σ_a ω(σ a) = n·ω(W) + Σ_{t<W} (ω t − ω(t+1))·#{σ ≤ t}`. If `#{σ ≤ t} ≤ #{τ ≤ t}` for every `t ≤ W`, then `Σ_a ω(σ a) ≤ Σ_c ω(τ c)`. So `Σ_c ω(τ c) < Σ_a ω(σ a)` yields a least `t ≤ W` with `#{τ ≤ t} < #{σ ≤ t}` (`cutoff`, by a decidable search). This replaces the infinite sum over weights in the source (`exists_nonzero_kernel_of_weighted_lt`, `RationalAbc/Weights/Kernel.lean`, alpoge-lean-deobfuscated, blob `980cd246e612402480a9e1779434d60085be9aec`) by finite summation by parts.

**12.2 Kernel vector. [checked]** (`Arithmetic.WeightedKernel`) Let `M c a ≠ 0 ⇒ τ c ≤ σ a`. At a cutoff `t` with fewer selected rows than columns, restrict `M` to rows `{τ ≤ t}` and columns `{σ ≤ t}`, take the primitive kernel vector of the restricted matrix (§10.1), and extend by zero. For a row `c` with `τ c > t`, every selected column has `σ a ≤ t < τ c`, so `M c a = 0` and the row equation holds. `weighted-kernel` returns the cutoff, the counts and a vector with `M x = 0`, supported on `σ ≤ t`, with no common divisor other than ±1. The weighted inequality is a sufficient condition, not a characterization of nonzero kernels. Example (`Arithmetic.WeightedKernelExample`): `σ = [0,0,3]`, `τ = [0,2,2,2]`, `x = 1/2`; scaled masses 17 and 14; the search returns `t = 0` (one row, two columns); `(1,−1,0)` is a kernel vector of `M = [1 1 1; 0 0 1; 0 0 2; 0 0 3]`. The extractor returns the primitive vector `(−1, 1, 0)` for this example (by `refl`).

## 13. Graded determinant bounds

**13.1 Filtrations. [checked]** (`Arithmetic.DeterminantGrading`) A filtration of a commutative ring is a family of predicates `F k` closed under `0`, `+`, `−`, with `F a · F b ⊆ F (a+b)`, `1 ∈ F 0`, and a relation `a ⊑ b` with `F a ⊆ F b`. Degree (`deg ≤ k`, `⊑ = ≤`) and p-adic valuation (`p^k ∣ x`, `⊑ = ≥`) are the two cases of interest.
**13.2 Theorem `det-grade`. [checked]** The determinant is the sum over words σ of `ε σ · ∏ᵢ A i (σ i)`. If each entry is 0 or lies in `F k` for a `k` admitted by a relation `Rl i j k`, and every permutation σ with admitted indices `kᵢ` has `Σ kᵢ ⊑ K`, then `det A ∈ F K`. Words that are not permutations have `ε σ = 0`; `ε σ ∈ F 0` because every sign factor is `0`, `1` or `−1`; for permutations `Σᵢ c(σ i) = Σⱼ c j` (`perm-vsum`, since insertion sort preserves weight sums). No degree is assigned to the zero entry, and no equality test in the ring is used.
**13.3 Balanced inequalities. [checked]** (`balanced`) If each nonzero entry satisfies `k + rᵢ ≤ γ + cⱼ`, then `det A ∈ F K` whenever `K + Σ rᵢ = nγ + Σ cⱼ`. Over polynomials this is the weighted-degree bound `degree + Σ rᵢ ≤ nγ + Σ cⱼ` for every nonzero determinant term. A concrete polynomial filtration needs a polynomial consumer (§ weighted elimination, not yet built); the statement here is generic.
**13.4 Valuation lower bound. [checked]** (`Arithmetic.DeterminantValuation`) For integers and a base `p`, if every permutation term has valuation ≥ K then `p^K ∣ det A` (`valuation-bound`). With row and column weights, `p^(rᵢ+cⱼ) ∣ Aᵢⱼ` gives `p^(Σr + Σc) ∣ det A` (`row-column-power`), which contains `Arithmetic.DeterminantRowPower` (`c = 0`). Example: `A = [[2,4],[3,2]]`, weights `r = (1,0)`, `c = (0,1)`: `4 ∣ det A = −8`. Together with `Arithmetic.SmithBudget` (upper bound from residue loci) this brackets `v_p(det A)`.
**[open]** Equality when the minimum term valuation is attained by a unique permutation, and the residue-sum criterion for cancellation when several permutations attain it. The two-sided bound itself is not claimed: the Smith budget bounds `v_p(det A)` by residue-locus counts, not by the minimum term valuation.

## 14. Opposition and splitting

**14.1 Opposition. [checked]** (`Lattice.Opposition`) For a joint multiplicity table `m` with row grades `a` and column grades `b`, *opposed* means `m i j > 0 ⇒ aᵢ + bⱼ = 0`. It is equivalent to `Σᵢⱼ mᵢⱼ (aᵢ + bⱼ)² = 0` (`opposed⇔defect-zero`): the terms are nonnegative, so the sum vanishes iff each term does; the sum is computed in ℕ with `|aᵢ + bⱼ|` and identified with the ℤ sum by `defect-cast`. With marginals `Rᵢ`, `Sⱼ`: `Σ Rᵢaᵢ + Σ Sⱼbⱼ = 0` (`first-moments`), `Σ Rᵢaᵢ² = Σ Sⱼbⱼ²` (`equal-norms`), and `Σ mᵢⱼaᵢbⱼ = −Σ Rᵢaᵢ² ≤ 0` (`pairing`, `norm-nonneg`). The proofs use the cellwise identities `m·(a+b) = 0`, `m a² = m b²`, `m a b = −m a²`, then the marginal reductions of `Lattice.Polarization`. Example: `Lattice.OppositionExample`.
**14.2 Splitting defect. [checked]** (`Lattice.Splitting`) In a lattice with bottom `⊥` and a modular ℕ-valuation `ρ`, for `A ∧ B ≤ ⊥` and any `S`, `ρ S + ρ ⊥ = ρ(S∧A) + ρ(S∧B) + δ(S)` with `δ(S) = ρ S ∸ ρ((S∧A)∨(S∧B)) ≥ 0`, because `(S∧A)∧(S∧B) ≈ ⊥` and `(S∧A)∨(S∧B) ≤ S`. For a strict valuation, `δ(S) = 0` iff `S ≈ (S∧A)∨(S∧B)`. In `M₃` (`Lattice.SplittingExample`) with `A`, `B` the coordinate lines of `F₂²`, the diagonal `C` has `δ(C) = 1` (non-split) and `δ(A) = 0`.
**[open]** The finite threshold cancellation criterion and its closure properties from `FiltrationOpposition.lean`; rational scaling and normalization. The hypotheses of the source were not audited against these two statements.

## 15. Rank-one tensors

**15.1 Coordinate-exchange criterion. [checked]** (`Tensor.RankOne`) A tensor `T` on `Index ds` is rank one if `T x = s·∏ₖ uₖ(xₖ)`. The criterion `T x · T y = T(x[q:=yq]) · T(y[q:=xq])` for every leg `q` (`Exchange`) holds for every pure tensor (`pure-exchange`). Conversely, for a pivot `p` with `T p ≠ 0` over a field, induction on the shape gives explicit factors (`pivot-factors`): exchange on the first leg with `y = p` gives `T(i,is)·T p = T(p₀,is)·T(i,ps)`, so `T(i,is) = (T(i,ps)/T p)·T(p₀,is)`, and the slice `T(p₀,·)` again satisfies the criterion. `recognize` finds the pivot by a finite search (`search`) using a decision for `x = 0` and returns either "all entries zero" or the factors. Zero-order tensors are scalars (pure); an empty leg makes `Index ds` empty and the zero case vacuous. Division by the pivot is used, so the statement is for fields; no claim is made for rings. Example over `F₃`: `Tensor.RankOneExample`.
The source criterion (TauCeti `LinearAlgebra/Tensor/RankLE.lean`) was taken from the research brief; the Lean file itself was not read.

## 16. Signed annihilator duality

**16.1 Definition. [checked]** A relation `R ⊆ Fᵃ × Fᵇ` over a finite field is presented by `A x + B y = 0`. Its signed dual is `D(R) = {(u,v) | ∀(x,y)∈R. x·u = y·v}`.

**16.2 Dual as an image. [checked]** (`Presentation.SignedDuality`, `dual-sound`, `dual-complete`) `(u,v) ∈ D(R)` iff there is `λ` with `u = Aᵀλ` and `−v = Bᵀλ`. Soundness is `λ·(Ax) + λ·(By) = 0`. Completeness applies the Fredholm alternative (`LinearAlgebra.Factorization.alternative`) to `[A | B]` and `(u, −v)`: if `(u,−v)` is not a row combination, some `(x,y) ∈ R` has `x·u − y·v ≠ 0`, contradicting `(u,v) ∈ D(R)`.

**16.3 Laws. [checked]** `D(D(R)) = R` (`rel⇒dual²`, `dual²⇒rel`; the rows `(Aᵢ, −Bᵢ)` are dual witnesses for `λ = eᵢ`). `D(id) = id` (`dual-id⇒eq`, `eq⇒dual-id`). `D(S∘R) = D(S)∘D(R)` (`Presentation.SignedComposition`, `compose-dual`, `dual-comp`): for `(u,w) ∈ D(S∘R)` the alternative applied to `T = [A B 0; 0 C D]` and `(u, 0, −w)` gives `λ₁, λ₂`, and the intermediate vector is `v = Cᵀλ₂ = −Bᵀλ₁`.

**16.4 Example. [checked]** (`Presentation.SignedDualityExample`) Over F₃, `R = {x = y}` has `(1,1) ∈ D(R)` and `(1,2) ∉ D(R)`. A dual that ignored the sign would admit `(1,2)`.

**16.5 Parallel composition. [checked]** (`Presentation.SignedParallel`) For extensional relations containing (0,0), `D(R₁ ∥ R₂) = D(R₁) ∥ D(R₂)` (`par-dual`, `par-dual⇒₁`, `par-dual⇒₂`).

**[open]** `D(R)` as a kernel presentation (needs `Presentation.Image` on the image form). No physical semantics is claimed.

## 17. Associated graded maps

**17.1 Block-triangular rank. [checked]** (`Presentation.BlockRank`, `rank-triangular`) For `P : m₁×n₁`, `Q : m₁×n₂`, `R : m₂×n₂` over a finite field, `rank P + rank R ≤ rank [[0 R]; [P Q]]`. Proof: `rank-stack` gives `rank [[0 R]; [P Q]] = rank [0 R] + rank([P Q]·K)`; `R = [0 R]·E₂` and `P = ([P Q]·K)·C` with `C = Coord·E₁`, because the vectors `(e,0)` lie in `ker [0 R]`. This is the two-step case of `operatorRank_blockDiagonal_le` (Alpöge, `RationalAbc/LocalEstimate/BlockDiagonal.lean`): the diagonal blocks of a filtration-stable map have total rank at most the rank of the map.

**17.2 Any number of grades. [checked]** (`Presentation.GradedRank`, `staircase-rank`) If `M` is built from the empty matrix by adding block rows and columns, the sum of the diagonal-block ranks is at most `rank M`.

**17.3 Dimension splitting. [checked]** (`Presentation.GradedDimension`, `split-dimension`) `nullity H = rank (π·K_H) + nullity [H; π]`: `dim S = dim π(S) + dim (S ∩ ker π)`. For a coordinate projection onto grade `i` this is the telescoping step `dim(S∩F≥i) = dim gr_i S + dim(S∩F≥i+1)`, so `dim gr S = dim S` follows by summing over grades (the summation itself is not formalized).

**[open]** Functoriality of stable maps on graded pieces; graded isomorphisms from filter-preserving isomorphisms. Only the rank and dimension statements of `BlockDiagonal.lean` are ported.

## 18. Determinant-weighted bases

**18.1 Problem.** Given candidate rows with integer weights `H`, a basis `B` of `n` independent rows has score `Σ H − v_p(det B)`. Rank over a finite field cannot see `v_p(det B)`; the score does.

**18.2 Cramer without division. [checked]** (`Arithmetic.WeightedBasis`, `cramer-det`, `cramer-entry`) For `Y = C·adj X`, the entry `Y a i` is the replacement determinant `D(X[i := row a of C])` (row linearity of `Matrix.Adjugate`), and `det X · det Y = (det X)ⁿ · det C`. The proof uses only `X·adj X = det X·I` and `det-mul`.

**18.3 Global optimality from one-row exchanges. [checked]** (`Arithmetic.WeightedBasisOptimal`, `exchange-optimal`) Let `p` be prime, `det X = p^{v_X}·u`, `det C = p^{v_C}·w`, `p ∤ u`, `p ∤ w`. If every replacement determinant `D(X[i := C a])` is 0 or satisfies `p^{H_C a + v_X} ∣ p^{H_X i}·D(X[i := C a])`, then `Σ H_C + v_X ≤ Σ H_X + v_C`, i.e. `score C ≤ score X`. Proof: `row-column-power` bounds `det` of the weighted transposed Cramer matrix; cancel `det X`, then the powers of `p`, then compare valuations. The certificate has `n²` entries and is checkable without enumerating bases. Example (`Arithmetic.WeightedBasisExample`): `p = 2`, `X = {x+y, x+3y}`, weights (2,1), `C = {x+y, x}`, weights (2,0); the scores tie at 2.

Source: the determinant-weighted basis maximum and its one-row exchange certificate, from the research note on simultaneous adelic comparison (§7.1 there); Lang, *Algebra*, XIII §4 (adjoint matrix).

**18.4 Converse. [checked]** (`Arithmetic.WeightedBasisConverse`) For `R = X[i := s]` with `det R = p^{v_R}·r`, `p ∤ r`: `score R ≤ score X ⇔ h_s + v_X ≤ H i + v_R ⇔ p^{h_s + v_X} ∣ p^{H i}·D(X[i := s])` (`score⇔exchange`, `inequality⇔divides`). Hence each entry of the exchange certificate is the statement that one single-row replacement does not improve the score; `one-row-optimal` combines this with 18.3. A basis is globally optimal iff no single-row replacement improves it.

**[open]** A finite optimizer returning a basis together with this certificate (exchange search, strictly increasing score); weights that are not natural numbers; singular bases (infinite valuation); rational energies and the piecewise-affine envelope in `1/r`.
## 19. Late ghost components

**19.1 Lifting congruence. [checked]** (`Arithmetic.GhostLift`, `lift-pow`, `lift-iter`) For any base `p ≥ 1`: `p^(j+1) ∣ a − b ⇒ p^(j+2) ∣ aᵖ − bᵖ`, from `(b+d)ᵖ = bᵖ + p·b^(p−1)·d + d²·T` (`binomial-remainder`). Iterating, `p ∣ a − b ⇒ p^(k+1) ∣ a^(p^k) − b^(p^k)`.

**19.2 Lift independence. [checked]** (`ghost-lift`) Let `w_m(x) = Σ_{i≤m} pⁱ·x_i^(p^(m−i))`. If `L ≤ m+1` and `p ∣ x_i − y_i` for all `i < L`, then `p^L ∣ w_m(x) − w_m(y)`: the coordinates `x_i`, `i ≥ L`, do not matter, and the first `L` matter only modulo `p`. Terms with `i < L` are divisible by `pⁱ·p^(m−i+1) = p^(m+1)`, terms with `i ≥ L` by `pⁱ`. `Arithmetic.GhostLiftExample`: `p = 2`, `x = (1,0)`, `y = (3,2)`, `w₁(x) − w₁(y) = −12`; for `m = 0` the congruence mod 4 fails.

Source: `OAI/NumberTheory/Beal/Jets/LateGhost.lean` (`late`, `late_trunc`), which defines the maps `W_n(R/p) → R/pⁿ` that this congruence makes well defined; here the statement is proved on integer coordinates, without Witt ring structure.

**[open]** The universal Witt structure polynomials and ring laws; the passage from integer coordinates to `R/p` coordinates; the Teichmüller-ideal statement of `teich_dvd_of_reduction`.

## 20. Successive observations

**20.1 Cardinality identity. [checked]** (`Group.SuccessiveObservations.Observe.successive`) For homomorphisms `f : G → H`, `g : G → K` of finite groups, `|im(f,g)| = |im f| · |g(ker f)|`, where `im(f,g) ⊆ H × K` is the image of `x ↦ (f x, g x)`. Sizes are sums of "has a preimage" indicators over the finite codomain; no kernel group, quotient or product setoid is built. For `f a = h`, right translation by `a⁻¹` identifies the pairs over `(h,k)` with the pairs over `(ε, k·(g a)⁻¹)`; right translation of `K` preserves sums (`Probability.Finite.Map.Injective.preserves`). Nonempty fibres of `f` therefore contribute `|g(ker f)|` each and empty fibres 0. Neither commutativity nor surjectivity is assumed. `Group.SuccessiveObservationsExample`: the XOR group, with `f = id` (`2 = 2·1`) and `f` constant (`2 = 1·2`).

**[open]** Iteration to a chain of observations `g₁, …, g_n` (`|im(g₁,…,g_n)| = Π_i |g_i(ker g₁ ∩ … ∩ ker g_{i−1})|`); the form for submodules of `(ℤ/pᵏ)ⁿ`.

## 21. Weighted polynomial elimination (smallest instance)

**21.1 Vanishing polynomial. [checked]** (`Arithmetic.WeightedPolynomial.vanishing-polynomial`) For `m < n` and `x ∈ ℤ`, the Hasse matrix `M r a = C(a,r)·x^(a−r)` (`r < m`, `a < n`) is triangular for `σ a = a`, `τ r = r` (`hasse-support`, from `C(a,r) = 0` for `a < r`). `Arithmetic.WeightedKernel.weighted-kernel` with constant `ω` returns a cutoff `t` and a coefficient vector with no common divisor other than ±1, supported on degrees `≤ t`, with `Σ_a C(a,r) x^(a−r) c_a = 0` for every `r < m`. `Arithmetic.WeightedPolynomialExample`: `x = 1`, `(X−1)³`, `m = 3`, `n = 4`.

**21.2 Taylor bridge. [checked]** (`Arithmetic.WeightedPolynomialTaylor`) `coeff-taylor`: the `r`-th coefficient of `f(X + x)` is `Σ_j C(j,r) x^(j−r) c_j`, by induction on `f` with Pascal's rule (`shift-zero`, `shift-successor`). Hence the Hasse observations are Taylor coefficients (`taylor-observation`), and `Polynomial.ListTaylor.jet⇒divides` gives `kernel⇒divides`: a kernel vector yields `(X − x)^m ∣ P` with an explicit quotient. `vanishing-divisible` combines this with `vanishing-polynomial`. Reference: Hasse (1936); Lang, *Algebra*, IV §1. This module needs `Polynomial.ListTaylor` from agda-polynomial-algebra (a setoid-equality port of agda-math commit `35766f1`), which is not in the revision pinned for the first release.

**21.3 Selected orders and non-constant weights. [checked]** (`vanishing-polynomial-at`) Rows observe the Hasse derivative of order `ρ i`, with weights `τ i = ρ i`. If `Σ_i ω(ρ i) < Σ_a ω(a)` for an antitone `ω`, a primitive polynomial annihilated by all observations exists. Orders above the degree bound are free rows, so `m` may exceed `n`: `Arithmetic.WeightedPolynomialExample.Weighted` uses `n = 4`, orders `0,1,5,6,7`, `ω t = 2^(7−t)` (masses 199 < 240) where the count criterion fails.

**[open]** Several evaluation points with different multiplicities; monic division, box normal forms and ideal-certificate homogeneous components (`atg_m2.md` §7).

## 22. Symmetric powers

**22.1 Coefficient matrix. [proved over any commutative ring, examples over ℤ checked]** (`Arithmetic.SymmetricPower.sym`) For `A = [a b; c d]`, substitution `x ↦ ax + cy`, `y ↦ bx + dy` on binary forms of degree `n` sends `x^(n−j) y^j` to `ℓx^(n−j) ℓy^j`, `ℓx = a + ct`, `ℓy = b + dt` (after `t = y/x`). Column `j` of `Symⁿ A` holds its coefficients. `Arithmetic.SymmetricPowerExample`: `Sym¹ A = A`, `Sym² [1 1; 0 1]` is Pascal's triangle, and for `A = [1 2; 3 4]` (det −2) `det Sym² A = −8 = (−2)³`, `det Sym³ A = 64 = (−2)⁶`.

**22.2 Identity and composition. [proved]** (`sym-id`, `sym-comp`) `Symⁿ I = I` and `Symⁿ(AB) = Symⁿ A · Symⁿ B` over any commutative ring. The proof uses the substitution `H n P = Σ_{k≤n} P_k Uⁿ⁻ᵏ Vᵏ` (`Arithmetic.HomogeneousSubstitution`), which satisfies `H (n+m) (P·Q) = H n P · H m Q` when `deg P ≤ n`, `deg Q ≤ m` (`mult`). With `U = ℓx A`, `V = ℓy A`, `H` sends `ℓx B` to `ℓx (AB)` and `ℓy B` to `ℓy (AB)`; hence it sends column `j` of `Symⁿ B` to column `j` of `Symⁿ(AB)`, and by linearity the coefficient of `tⁱ` in the image of `Σ_k (Symⁿ B)_{kj} tᵏ` is `Σ_k (Symⁿ A)_{ik} (Symⁿ B)_{kj}`. Degree and valuation bounds for products and powers are in `Arithmetic.PolynomialBounds`.

**22.3 Triangular case. [proved over any commutative ring]** (`Arithmetic.SymmetricPowerTriangular`) With `E(n) = 0 + 1 + … + n`: if `c = 0` then `Symⁿ A` is upper triangular (column `j` has degree ≤ `j` because `ℓx = a` is constant), and if `b = 0` it is lower triangular (column `j` is divisible by `tʲ` because `ℓy = d·t`). In both cases the diagonal entry `j` is `aⁿ⁻ʲ dʲ` and `det Symⁿ A = (ad)^E(n)`; `E(n)` appears because both exponent lists run through `0, …, n`.

**22.4 Determinant. [proved over ℤ]** (`Arithmetic.SymmetricPowerDeterminant.det-sym`) `det Symⁿ A = (det A)^E(n)`, that is `(det A)^(n(n+1)/2)`. If `a ≠ 0`, put `L = [1 0; −c a]`. Then `L` is lower triangular, `L·A = [a b; 0 Δ]` is upper triangular, and `Symⁿ(L·A) = Symⁿ L · Symⁿ A` (22.2) with `det Symⁿ L = aᴱ`, `det Symⁿ(LA) = (aΔ)ᴱ` (22.3) gives `aᴱ det Symⁿ A = aᴱ Δᴱ`; cancel the non-zero integer `aᴱ`. The same cancellation gives `Δ = det A`. If `a = 0 ≠ c`, apply this to `U·A` with the shear `U = [1 1; 0 1]`, whose top-left entry is `a + c ≠ 0` and for which `det U = det Symⁿ U = 1`. If `c = 0`, use 22.3. No division and no localisation are used. Examples (`Arithmetic.SymmetricPowerExample`): `n = 0`, a singular matrix, a zero pivot with `c ≠ 0`, and both triangular orientations.

**22.5 Divisibility of entries. [proved over any commutative ring]** (`Arithmetic.SymmetricPowerDivisibility.entry-div-b`, `entry-div-c`) Write `m ∸ k = max(m − k, 0)`. If `ξ ∣ b` then `ξ^(j∸i)` divides the entry in row `i`, column `j` of `Symⁿ A`; if `ξ ∣ c` then `ξ^(i∸j)` divides it. Of the `j` factors `b + dt` of column `j`, at most `i` contribute `t`, so at least `j − i` contribute `b`; likewise at least `i − j` of the `t`'s in the coefficient of `tⁱ` must come from the factors `a + ct`. The proof multiplies the factors one at a time, keeping the invariant `ξ^(k∸i) ∣ coeff i` (raised from `k` to `k+1` by a factor `b + dt` with `ξ ∣ b`) or `ξ^(i∸k) ∣ coeff i`. Quotients are explicit, so zero entries and the boundaries `i = 0`, `j = 0` need no separate treatment. Example: for `B = [1 6; 3 2]`, the corner entry of `Sym³ B` is `216 = 27·2³` and the opposite corner is `27 = 1·3³`.

**22.6 Characteristic two. [examples checked]** (`Arithmetic.SymmetricPowerCharTwoExample`) Over F₂ (xor, ∧), `Sym² [1 1; 0 1] = [1 1 1; 0 1 0; 0 0 1]`: the binomial coefficient 2 of Pascal's triangle vanishes. The composition law and the triangular determinant are proved for every commutative ring, so they hold here; `det Sym³ [1 1; 1 0] = 1`.

**[open]** The determinant identity over arbitrary commutative rings (planned: adjoin `T`, replace `a` by `a + T`, cancel the monic `(a+T)ᴱ`, set `T = 0`); naturality under ring homomorphisms.

**18.5 Exhaustive search. [proved]** (`Arithmetic.WeightedBasisSearch`, `IntegerValuation`) For a prime `p`, a pool of rows with weights, and bases formed by selecting `n` pool rows, `search` enumerates all selections and returns either evidence that all are singular, or a selection `b` with `Σ H_v + e_b ≤ Σ H_b + e_v` for every admissible `v` (`e` = exponent of `p` in the determinant; maximal score `Σ H − e`). `certificate` turns the optimum into the one-row exchange certificate `p^(H s + e_b) ∣ p^(H_b i)·D(X_b[i := s])` (or `D = 0`) for every pool row `s` and position `i`, the hypothesis of `exchange-optimal`. No complexity claim: the enumeration has `N^n` candidates. Example: `Arithmetic.WeightedBasisSearchExample`.

**23. The kernel of the second exterior power. [proved]** (`Arithmetic.ExteriorSquare`, `ExteriorSquareExample`) For an `m×m` matrix `B` let `∧²B` be its 2×2 minors. Over any commutative ring and `m ≥ 3`, `∧²B = I` iff `B = c·I` with `c² = 1` (`wedge²-scalar`, `scalar-wedge²`). The proof uses no division: for distinct `i,k` pick a third index `j`; the minor on `i,j` equals 1, and the identity `B_ki·(B_ii B_jj − B_ij B_ji) = B_ii·(B_ki B_jj − B_kj B_ji) − B_ji·(B_ki B_ij − B_kj B_ii)` shows `B_ki = 0`. Then `B_ii B_jj = 1` for `i ≠ j`, and a third index makes all diagonal entries equal. Remarks: for `m = 2`, `∧²B = det B`, so `[1 1; 0 1]` has `∧²B = I` without being scalar; and in `ℤ/8`, `3² = 1` while `3 ≠ ±1`. Source: TauCeti `ExteriorPower/Kernel.lean` (constructive counterpart using minors). Open: composition by 2×2 Cauchy–Binet and naturality.

**24. Fermat and Dwork's criterion over ℤ. [proved]** (`Arithmetic.IntegerFermat`, `IntegerDwork`, `IntegerDworkExample`)
- `fermat`: for a prime `p` and every integer `a`, `p ∣ a^p − a`, with an explicit witness. For naturals it follows from Fermat's theorem `a^(p−1) ≡ 1` in `Prime.Field` (agda-number-theory); for `a = −(n+1)` the natural `b = (p−1)(n+1)` satisfies `p ∣ a − b`, and `GhostLift.lift-pow` transfers the congruence.
- `shift-div`: with `S_g(x) = Σ_{i≤g} p^i x_i^(p^(g+1−i))`, `p^(g+1) ∣ S_g(x) − w_g(x)`. Term `i` is `p^i (a^(p^(k+1)) − a^(p^k))`, `k = g−i`; Fermat and `lift-iter` give `p^(k+1)`.
- `dwork-iff`, `dwork-complete`: integer ghost components `w_m(x) = Σ_{i≤m} p^i x_i^(p^(m−i))` satisfy `p^(h+1) ∣ w_(h+1) − w_h`, and every sequence `z` with these congruences is `w(x)` for coordinates built by exact division `x_(g+1) = (z_(g+1) − S_g(x))/p^(g+1)`.
- `ghost-injective`, `round-trip`: coordinates are unique (p^m cancels in ℤ) and recovered from their ghost components. Cancellation is not available in torsion rings; the universal-polynomial version needs a torsion-free coefficient ring.
Not done: the universal (polynomial) version, which needs substitution into multivariate polynomials.
Reference: M. Hazewinkel, *Witt vectors. Part 1*, arXiv:0804.3888, Dwork's lemma. Checking `IntegerDwork` takes ~8 s; the quotient `quot` is `abstract` because normalizing it exhausted 8 GiB.

**25. Hermite interpolation. [proved]** (`Arithmetic.TruncatedInverse`, `HermiteInterpolation`, `HermiteInterpolationExample`)
- `inverse-mod`: if the constant coefficient of `f` is a unit, `f` is invertible modulo `Xⁿ` over any commutative ring. With `v·f = 1 + e`, `e = X·w`, the sums `G_{k+1} = 1 − e·G_k` satisfy `(1+e)·G_k = 1 − (−e)^k`, and `(−e)^n ≡ 0 mod Xⁿ`.
- `hermite`: for pairwise separated nodes `aᵢ` (`aᵢ − aⱼ` a unit) with multiplicities `mᵢ` and any Taylor data `Rᵢ`, there is `P` with `deg P < M = Σ mᵢ` and `coeff (taylor aᵢ P) k = coeff Rᵢ k` for `k < mᵢ`. Triangular construction, one node at a time: with `B = Π (X − bⱼ)^mⱼ` over the other nodes, `Q = take m ((R − taylor a P₁)·C)` where `C` inverts `taylor a B` mod `Tᵐ`, and `P = P₁ + B·Q(X − a)`. The added term has vanishing jets at the other nodes because `(X − bⱼ)^mⱼ ∣ B` (`divides⇒jet`).
- Rank. On polynomials of degree `< D` the jet map is onto when `D ≥ M` (`hermite` and `Lt-mono`) and one-to-one when `D ≤ M` (`Algebra.Polynomial.JetInterpolation.zero-of-jets`, over a domain), so its rank is `min(D, M)`. Collinear jet ranks and cleared Hasse operators are not yet derived.
Source: *Duals of Multiplicity Codes*, Theorem 3.1 (triangular Hermite construction). This replaces a CRT argument; no Gröbner bases are used.

### Prime powers and minors

Let M have m rows and r nonzero Smith pivots dᵢ. Modulo pᵏ, a pivot of valuation aᵢ contributes p^min(k,aᵢ) output cosets. Each of the m−r unused rows contributes pᵏ. Thus the exponent of the cokernel order is

    E(M) = Σᵢ min(k,aᵢ) + (m−r)k.

[ModularCokernel](https://github.com/verify-right/agda-module-theory/blob/develop/src/Arithmetic/ModularCokernel.agda) divides the ambient order by the image order and uses the finite group index sequence to prove E(BA) ≤ E(B) + E(A). This extends the image counting argument in [Feng, Corollary 17.2, “A statistical reading of the Smith factors”](https://arxiv.org/abs/2612.21913v1) to rectangular matrices and arbitrary primes. Conditional entropy requires a separate probability argument. The individual valuations also enter [Eto, Example 5.2, “Smith normal form”](https://hexagonmath.org/2612.01637v1). Their sum alone cannot recover the truncated counts.

Let D be the product of the pivots. [SmithMinor](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithMinor.agda) factors M through an r × r matrix of determinant D. Hence D divides every r × r minor. Conversely, integral left and right multipliers recover that square matrix. Expanding the determinant of their product with M twice expresses D as an integral linear combination of minors. If all minors vanished, D would vanish, contradicting positivity. [MinorSelection](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/MinorSelection.agda) shows that the resulting witness uses distinct rows and columns. Replacing one of two equal rows by the other leaves the matrix unchanged, while alternation forces its determinant to vanish. Transposition gives the column argument.

For any finite set S of primes, [SmithPrimeBudget](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithPrimeBudget.agda) gives

    ∏_{p ∈ S} p^vₚ(D) ≤ D ≤ |det N|

for each nonzero r × r minor det N. The first product divides D by Euclid’s lemma. This proves an arithmetic step of *Arithmetic Tensor Geometry Done Right*, Theorem 13.3, “Adelic comparison for integer matrices”, pp. 78–79. Why is r the rational rank? For k > r, the saturation factorization passes through r coordinates. In the determinant expansion of a k × k minor, every choice of k intermediate indices repeats one. Each term therefore vanishes. The embedding ℤ → ℚ preserves determinants and reflects zero. Hence the largest size of a nonzero rational minor is exactly r. [RationalRank.smith-rank](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/RationalRank.agda) uses this determinantal definition of rank.

Squaring the inequalities avoids square roots. By [Hadamard’s inequality](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Matrix/IntegerHadamard.agda), D² ≤ det(N)² ≤ ∏ᵢ ∑ⱼ Nᵢⱼ². The same upper bound holds for the squared finite prime product. For diag(2,3) it equals 4 × 9 = 36. [SmithHadamard](https://github.com/verify-right/agda-linear-algebra/blob/develop/src/Arithmetic/SmithHadamard.agda) stops at the row product. The full comparison still needs the Frobenius estimate, local means and logarithms.

## 23. Contractions and recursive cancellation

A chain complex (C, d) over a field often has much smaller homology than chains. A *special contraction* onto
(N, dN) consists of maps ι : N → C, π : C → N and a homotopy h with πι = 1 and ιπ + dh + hd = 1, plus side
conditions (`Algebra.SpecialContraction`). If dN = 0, then N is the homology: ι picks representatives, π reads
coordinates of classes, and h writes any cycle z as ι(πz) + d(hz) (`SpecialContraction.Homology`).

Gaussian elimination produces such contractions. If the coefficient of y in d x is invertible, the pair x, y can be
removed (`Algebra.ElementaryCancellation`). Repeating this while a nonzero coefficient remains reduces any square-zero
differential over a discrete field to one that is zero (`Algebra.RecursiveCancellation.reduce`). For a graded complex the
search uses only pivots between adjacent degrees, and ι, π keep degree while h lowers it by one
(`Algebra.GradedRecursiveCancellation.reduce-graded`). Example: on F₂² with d e₀ = e₁, one step cancels the pair and
leaves N = 0, so the complex is acyclic.

## 24. Künneth by contracting tensor products

Given contractions of C₁ and C₂ onto their homology, the tensor differential d₁ ⊗ 1 + σ ⊗ d₂ contracts onto
H(C₁) ⊗ H(C₂), with ι₁ ⊗ ι₂, π₁ ⊗ π₂ and homotopy h₁ ⊗ 1 + e₁σ ⊗ h₂ (`Algebra.KunnethCore`). Here σ is a sign matrix
with σσ = 1 that anticommutes with d₁ and h₁. For graded complexes σ = (−1)^deg (`Algebra.FieldKunneth`; degreewise
counts in `Algebra.ProductGrading.product-dimension`: βₙ = Σ_{p+q=n} β_p β_q). In characteristic two σ = 1 works without
a grading (`Algebra.Char2Kunneth`): the single-sector product of codes has k = H₁ H₂. For arrangements, the chains of a
product arrangement are chains of pairs and the deletion differential is d_A ⊗ 1 + σ_A ⊗ d_B
(`Presentation.ProductSubsets.differential`).

## 25. Distributive arrangements and adapted bases

A family of subspaces has an *adapted basis* if every subspace in the lattice it generates is spanned by the basis
vectors it contains. Distributivity is necessary (`Algebra.AdaptedDistributive`) and it can be decided by finitely many
checks on joins of meets of the generators (`Lattice.DistributivityDecision`, `Presentation.SubspaceDistributivity`).
It is also sufficient: for each join-irreducible J pick a complement of J⁻ (the join of the elements below J) inside J;
the union of these blocks is an adapted basis (`Presentation.AdaptedBasis`). Spanning follows by induction on
dimension; independence follows from the count v(X) = v(⊥) + Σ_{J ≤ X} (v(J) − v(J⁻)), proved by removing a maximal
join-irreducible (`Lattice.BirkhoffValuation`). Counterexample: in F₂³ the planes x₁ = 0, x₂ = 0 and the line ⟨e₁ + e₂⟩ are
not distributive (`Presentation.NonDistributiveF2`), yet the arrangement complex with x₃ = 0 added is acyclic, so
acyclicity does not give an adapted basis.

## 26. Explicit contraction of distributive arrangement complexes

In adapted coordinates every Aᵢ is a coordinate subspace, so the arrangement complex splits into one complex per
coordinate. Covered coordinates are contracted by inserting the least index of their support; uncovered coordinates
survive only at the empty set (`Algebra.CoordinateContraction`). Transporting back gives H′ with ∂H′ + H′∂ + P = 1,
where P projects onto V / ΣAᵢ (`Presentation.ArrangementContraction.homotopy′`, `H′-in`).

## 27. Border rank is at least flattening rank

A polynomial degeneration of a tensor T with r terms is a sum of r products of polynomial vectors whose coefficients
below degree h vanish and whose degree-h coefficient is T (`Tensor.Degeneration.Approx`). If T has an r′ × r′
identity block across a cut of its legs, then r′ ≤ r (`Tensor.BorderFlattening.border-cut`). Proof: collect the left and
right factors into matrices X, Y; det(XY) starts with X^{hr′} (`Tensor.LeadDeterminant`), but vanishes if r < r′ by
Cauchy–Binet (`Tensor.RectangularDeterminant`).

## 28. Product codes: support calculus

Contracting a product-code vector ψ (an n₁ × n₂ matrix) with a cocycle h̄ of the second factor gives a chain map that
never increases Hamming weight (`QEC.SupportCalculus.contract-chain`, `contract-weight`). Product coordinates
⟨ψ, h̄₁ ⊗ h̄₂⟩ vanish on boundaries (`coord-boundary`), checks of the product have weight at most w₁ + w₂
(`check-weight`), and outer products have multiplicative weight (`outer-weight`). Chain isomorphism alone does not
preserve distance: two conjugate square-zero operators on F₂⁴ give distances 1 and 2 (`QEC.ChainIsoDistance`).

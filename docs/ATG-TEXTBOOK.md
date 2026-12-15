# Constructive arithmetic tensor geometry: working textbook

Chapters are ordered by mathematical dependency. Each chapter is updated in place when a development changes.
Agda results live in `agda-linear-algebra` (branch `atg-finite-tensor`, tip `f0ff79c`, based on `a9d52d3`) and
`agda-tensor-geometry` (branch `main`). All modules cited here type-check under Agda 2.9.0 with `--safe --without-K`;
no postulates. Nothing is published. "Checked" means type-checked by Agda; Lean sources are cited for provenance, not trusted.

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

**Second instance (`Lattice.ExponentVectors`).** Exponent vectors `Fin k → ℕ` with pointwise order, max and min, valued by the sum of the entries
(the divisor lattice of a number with `k` prime factors). Example (`Lattice.ExponentVectorsExample`, by `refl`): `12 = (2,1)` and `18 = (1,2)` over the primes `(2,3)`;
`lcm = 36`, `rel 12 18 = total(2,2) ∸ total(1,2) = 1`, `rel 18 12 = 1`, `dist = 2`. This is the factorization metric on divisors.

**Reuse.** Only `Data.Nat` and stdlib order-theoretic lattices.

**Provenance.** `ValuedLattice`, `rel`, `rel_eq_val_sup_sub`, `rel_triangle`, `rel_sup_le` in `alpoge-lean-deobfuscated`
(`Edition/P/Auxiliary/V/ValuedModularLatticesAndCompleteness.lean`, reading edition at revision `d64325de`; navigation aid only,
original not yet traced to the verified MIT archive).

---

## Open questions
1. Is `Factor` with a determinantal argument enough to give `lower-bound` over every nonzero commutative ring, avoiding finite fields?
2. Direct-sum restriction witnesses (`S ⊕ T`): which zero-padding conventions make `Restricts` a semiring-ordered preorder, and what is the correct statement at arity 0 and 1?
3. Is the `rel` distance on the subgroup lattice of `ℤ/n` equal to the prime-factorization metric on divisors, `Σ_p |v_p(a) − v_p(b)|`? On exponent vectors this holds termwise (`Lattice.ExponentVectors`); the identification of exponent vectors with the subgroup lattice of `ℤ/n` (via `NumberTheory.Valuation` prime-power factorizations) is not formalized.
4. Can the cut-rank formula for subgroup indicators be proved without enumerating coset representatives, using only `rel` from Chapter 4 and the equality tensor of Chapter 3?

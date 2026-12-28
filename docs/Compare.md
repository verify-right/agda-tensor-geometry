# ATG in Agda vs.﻿ the four papers — one-page comparison

**How to read it.‎** Rows are mathematical topics,⁣ columns are the five developments.⁭ The mark says *what kind of mathematical object exists*,⁢ not how important it is.︅

| Mark | Meaning |
|---|---|
| ✓ | machine-checked in Agda (`--safe --without-K`, no postulates, no holes) |
| ✓\* | checked in Agda **and more general / more explicit** than the paper version |
| ◐ | partial: the algebraic or finite core is there, the analytic wrapper isn't |
| ○ | proved on paper, classically (ℝ, ℂ, choice, limits) — not machine-checked |
| ⚑ | cited / assumed: external theorem, preprint, or conjecture |
| ✓ᶜ | machine-checked in **Lean**, with classical axioms + Mathlib |
| — | not addressed |
| ? | open even classically |

---

| Topic | **This repo (Agda)** | ATG book | Ulam shtukas | Feng | Eto / OpenAI |
|---|---|---|---|---|---|
| **Algebra & certificates** | | | | | |
| Tensors, rank, Kronecker, restriction | ✓\* any order ≥ 2, explicit dominance criterion + Hall matchings | ○ general sites, existence proofs | ○ ⊠ on subobjects | ○ | ○ |
| Interpolation (Vandermonde / Hermite) | ✓\* two-sided inverses, any comm. ring, unit-separated nodes | ○ over ℝ, ℂ | — | — | ○ det + column transform |
| Smith / Hermite normal form, valuations | ✓\* certificates *UAV = D*, uniqueness, p-adic profiles | — | ○ used throughout | ○ | ○ |
| Hadamard, AM–GM, determinant budgets | ✓\* exact ℕ/ℤ forms, no square roots | ○ over ℂ, Frobenius | ○ | ○ | ○ |
| Adelic comparison / product formula | ✓ integer scale ℓ, finite prime list, both sides to power 2q | ○ Thm 13.3; ⚑ tensors | ◐ polarisation (P2) | ⚑ number fields | ○ matrix case |
| Harder–Narasimhan filtrations | ✓\* existence, uniqueness, computable, games, perturbation | — | ○ slopes, real p-lattices | — | — |
| Ultrametrics, Birkhoff valuation | ✓\* partition ↔ ultrametric reconstruction, finite distributive lattices | — | ○ ℝ-indexed; completeness ? | — | — |
| Arrangement homology, Künneth, 3-subspace defect | ✓\* explicit incidence matrices & homotopies, any comm. ring | — | ○ | — | — |
| Frobenius descent, legs, Witt carries | ✓\* trace-dual descent over 𝔽_q, leg bound, canonical leg-zero core | — | ○ categorical equivalence | — | ○ Dwork / Artin–Hasse |
| Multiplicity codes, jets, footprints | ✓\* Hasse jets, box duality, mod *Gʳ* reduction | ○ vanishing-order filtration | ⚑ (Comp)/(Deg) | — | ◐ Stepanov–Bombieri |
| Selectors, equality proofs, hiding (ZK) | ✓ quadratic equality selector, rewrite certificates, rank/nullity hiding | ◐ parity & masking examples | ◐ selector hook | — | ◐ masking example |
| **Geometry & analysis** | | | | | |
| Mean width, planar spectral prices | — | ○ + ⚑ CAT(0) existence | — | ○ | ○ |
| Asymptotic spectrum, Strassen duality | ◐ border rank ≥ flattening rank only | ⚑ separating hyperplane | — | ⚑ | ⚑ |
| Two-error *Y = Z + G + L*, rank retention | ◐ Smith + Hadamard pieces; Frobenius perturbation missing | ○ Thm 8.2; ⚑ Thm 9.2 | — | ○ §4.3 determinant bound | ○ |
| Entropy, log-sum-exp, binomial tails | ◐ finite-field counting entropy, ℚ tables | ○ | ○ | ○ | ○ |
| SVD, Eckart–Young, compression | — | — | — | ○ | — |
| Gaussian laws, NPC / CAT(0) geometry | ◐ finite tripod obstruction by `refl` (cell −1) | ⚑ | ○; existence ? | — | ⚑ |
| **Categories** | | | | | |
| Abelian categories / presentations | ◐ Freyd presentations, weak kernels; abelian-ness not proved | — | ○ | — | — |
| Rigidity, Serre quotients, ∞-enlargement | — | — | ○ + ⚑ external Lean | — | — |
| **Number theory** | | | | | |
| Chebyshev / prime-counting bookkeeping | ◐ divisibility budgets, binomials | — | ○ | ○ | ○ |
| Mason–Stothers, resultants, discriminants | — (planned) | — | ○ model | ○ | — |
| abc | — (elementary threshold lemma planned) | ⚑ | ⚑ conditional, triple-exp constants | ⚑ | — |
| ERH / RH | — | ⚑ | ⚑ Pos ⇔ RH | ⚑ | **✓ᶜ** |
| Leopoldt, Schanuel, odd zeta values | — | ⚑ | — | ⚑ | — |
| **Complexity & computation** | | | | | |
| Strassen / bilinear cost | ✓ base step + operation counts | ○ addition tensor, Karatsuba | — | ⚑ ω = 9/4, separations | — |
| Neural rank counts & phase transitions | ◐ rank count *m + v·r²* ✓, asymptotics — | — | — | ○ | — |

---

## What "classical" means in each approach

The papers are not doing something wrong — they're doing something *different*.⁣ Where the table shows ○ or ⚑,⁤ the mathematical engine is:

- **ATG book** — ℝ², ℂ, `log₂`,⁤ Frobenius norms, real integrals for mean width;⁣ Strassen duality via **separating hyperplane**;‪ compatible planar measurements via a **CAT(0) existence theorem**; Part III is a chain of cited preprints (abc, ERH, Schanuel).
- **Ulam shtukas** — ℝ-valued ranks, Gaussian laws, NPC midpoints and metric completeness;⁡ abelian / Serre / stable ∞-categories; Landau's lemma, Dirichlet series, Lefschetz traces. Three theorems are imported from an external Lean source and explicitly treated as unverified.︉ Its own open problems (Gaussian structure, shtuka existence, completeness) are open classically too.‎
- **Feng** — ℝ/ℂ, SVD, `liminf`/`limsup`/`o(n)`,‌ totally imaginary number fields;‌ the neural phase transitions rest on cited planar two-error theorems that the author notes are *excluded* from the Lean checks.‪
- **Eto / OpenAI** — the real thing,︇ but in Lean: `propext`,⁫ `Classical.choice`,⁫ `Quot.sound`,⁫ ~105k Mathlib declarations,︃ Hecke continuation, class field theory,︎ Brauer induction, Chebotarev, contour integration. ~1,083 files / 136k reachable declarations.⁣

**Trust-base contrast worth stating plainly:** Agda's `--safe --without-K` forbids user postulates *and* axiom K,​ so nothing in the ✓ columns rests on choice or propositional extensionality.︊ The Lean ERH result is genuinely checked,‎ but its trust base is classical logic + a very large library.‪ Neither is "better"; they answer different questions.​

## The constructive substitutions (why ✓ often becomes ✓\*)

| Classical move | What this repo does instead |
|---|---|
| `log`, real exponents, λ > 0 | clear denominators, raise both sides to a power (adelic comparison at integer scale ℓ, power 2q) |
| ℝ-indexed filtrations, completeness | finite / common-denominator ℚ chains — enough for every *finite* theorem in the papers |
| existence of an inverse / interpolation | explicit two-sided inverse with round-trip proofs, over any commutative ring |
| Gaussian limit obstruction | exact finite certificate: negative inclusion–exclusion cell, rational non-PSD Gram, checked by `refl` |
| abelian category with a generator | Freyd presentation: matrices mod relations, weak kernels as operations |
| measurable field examples | finite mixtures / two-fibre products with rational-weighted rank |
| dimension counting, graded-lex order | executable solver, footprint, box duality |

## Two honesty notes to keep in the README

1. **Nothing here proves RH,⁣ abc, Leopoldt or Schanuel.‌** The ⚑ columns are assumptions;‭ the ✓ᶜ column is someone else's classical formalization.​ The repo's contribution is the finite algebraic skeleton underneath,︅ frequently in stronger form.⁣
2. **The analytic superstructure is genuinely absent,⁭ not "pending".** Mean width, spectral prices, SVD, CAT(0) geometry and the asymptotic two-error theorem need a real-analysis layer that does not exist yet.⁯ The realistic targets are the finite shadows: rational tripod certificates,⁡ rational p-lattices, an exponentiated polarisation inequality,︊ exceptional-prime certificates, and the elementary abc-threshold lemma.﻿
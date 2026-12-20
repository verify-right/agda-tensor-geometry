{-# OPTIONS --safe --without-K #-}
-- Corner tests that keep exactly the arithmetic progressions.
--
-- Three wires run around a triangle and carry labels i, j, k ∈ ℕ. Each corner
-- sees two labels: one sees (i, j), one sees (j, k) and one sees (i, k). Fix
-- a set B ⊆ ℕ of allowed steps. The corners keep a triple when
--
--   j = i + a,   k = j + b,   k = i + 2c,   for some a, b, c ∈ B.
--
-- The first two corners test a step and the third tests half the gap. Each
-- test is an equation; truncated subtraction k ∸ j would turn the negative
-- differences of mis-ordered labels into 0.
--
-- B is progression-free if a, b, c ∈ B and a + b = 2c imply a = b = c. For
-- a = b the conclusion holds in every B, so this says that B contains no
-- three distinct numbers in arithmetic progression. If all three tests pass,
-- cancelling i gives a + b = 2c (`step-sum`), hence a = b = c (`steps-agree`).
-- So for progression-free B the surviving triples are exactly the
-- progressions (i, i + u, i + 2u) with u ∈ B (`survives⇔progression`). The
-- backward direction holds for every B (`progression⇒survives`). A
-- progression is determined by any one of its three pairs (`first-pair`,
-- `second-pair`, `outer-pair`): the pair gives u by cancellation, and u gives
-- the third label. Hence each corner can name the whole surviving triple
-- (`survivor-first`, `survivor-second`, `survivor-outer`). Without the
-- hypothesis the steps 1, 3 and half gap 2 pass all three tests, and no
-- single pair determines the triple (Arithmetic.TriangleSupportExample).
--
-- Source: the restriction of three identity wires to a diagonal that ends
-- §5.1, pp. 24–25, after Proposition 5.2, of OpenAI, "Euclidean geometry in
-- the asymptotic spectrum of tensors" (2026):
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=25
-- This module proves the two finite claims there: "the two consecutive
-- differences must then be equal" and "each surviving triple is determined by
-- any one of its pairs". The paper cites the construction to F. A. Behrend,
-- "On sets of integers which contain no three terms in arithmetical
-- progression", PNAS 32 (1946) 331–332, https://doi.org/10.1073/pnas.32.12.331,
-- to M. Christandl, P. Vrana and J. Zuiddam, "Asymptotic tensor rank of graph
-- tensors: beyond matrix multiplication", https://arxiv.org/abs/1609.07476,
-- and to V. Strassen, "Relative bilinear complexity and matrix
-- multiplication", J. reine angew. Math. 375/376 (1987).
--
-- Not formalized: the count of at least ⌊n/3⌋|B| surviving triples in [n]³,
-- Behrend's construction of progression-free B ⊆ [⌊n/3⌋] of size n^(1-o(1)),
-- and the price bound 2δ({a, b, z}) ≤ d(a, b) + d(b, z) + d(z, a) they give.
module Arithmetic.TriangleSupport where

open import Level using (Level)
open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Nat.Properties
  using (+-assoc; +-identityʳ; +-cancelˡ-≡; +-cancelʳ-≡; *-cancelˡ-≡)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality
  using (_≡_; refl; sym; trans; cong)

private variable
  ℓ : Level
  B : ℕ → Set ℓ

------------------------------------------------------------------------
-- Steps, tests and progressions

-- a + b = 2c in B forces a = b = c.
ProgressionFree : (ℕ → Set ℓ) → Set ℓ
ProgressionFree B = ∀ {a b c} → B a → B b → B c → a + b ≡ 2 * c → a ≡ c × b ≡ c

-- y = x + a for a step a ∈ B: the tests at (i, j) and at (j, k).
Step : (ℕ → Set ℓ) → ℕ → ℕ → Set ℓ
Step B x y = Σ ℕ λ a → B a × y ≡ x + a

-- y = x + 2c for some c ∈ B: the test at (i, k).
HalfGap : (ℕ → Set ℓ) → ℕ → ℕ → Set ℓ
HalfGap B x y = Σ ℕ λ c → B c × y ≡ x + 2 * c

-- All three corner tests pass.
Survives : (ℕ → Set ℓ) → ℕ → ℕ → ℕ → Set ℓ
Survives B i j k = Step B i j × Step B j k × HalfGap B i k

-- (i, j, k) = (i, i + u, i + 2u) for a common step u ∈ B.
Progression : (ℕ → Set ℓ) → ℕ → ℕ → ℕ → Set ℓ
Progression B i j k = Σ ℕ λ u → B u × j ≡ i + u × k ≡ j + u

------------------------------------------------------------------------
-- Arithmetic

double : ∀ u → 2 * u ≡ u + u
double u = cong (u +_) (+-identityʳ u)

halve : ∀ {u u′} → u + u ≡ u′ + u′ → u ≡ u′
halve {u} {u′} e = *-cancelˡ-≡ u u′ 2 (trans (double u) (trans e (sym (double u′))))

-- Two consecutive steps make the outer gap.
outer-gap : ∀ {i j k u} → j ≡ i + u → k ≡ j + u → k ≡ i + (u + u)
outer-gap {i = i} {u = u} e₁ e₂ = trans e₂ (trans (cong (_+ u) e₁) (+-assoc i u u))

-- Cancelling i: the two steps add up to twice the half gap.
step-sum : ∀ {i j k a b c} → j ≡ i + a → k ≡ j + b → k ≡ i + 2 * c → a + b ≡ 2 * c
step-sum {i = i} {a = a} {b} {c} e₁ e₂ e₃ = +-cancelˡ-≡ i (a + b) (2 * c)
  (trans (sym (+-assoc i a b)) (trans (cong (_+ b) (sym e₁)) (trans (sym e₂) e₃)))

------------------------------------------------------------------------
-- Surviving triples are progressions

steps-agree : ∀ {i j k a b c} → ProgressionFree B → B a → B b → B c →
              j ≡ i + a → k ≡ j + b → k ≡ i + 2 * c → a ≡ c × b ≡ c
steps-agree {c = c} pf a∈ b∈ c∈ e₁ e₂ e₃ = pf a∈ b∈ c∈ (step-sum {c = c} e₁ e₂ e₃)

survives⇒progression : ∀ {i j k} → ProgressionFree B → Survives B i j k → Progression B i j k
survives⇒progression {j = j} pf ((a , a∈ , e₁) , (b , b∈ , e₂) , (c , c∈ , e₃))
  with a≡c , b≡c ← steps-agree pf a∈ b∈ c∈ e₁ e₂ e₃
  = a , a∈ , e₁ , trans e₂ (cong (j +_) (trans b≡c (sym a≡c)))

-- Every progression passes the tests, for every B.
progression⇒survives : ∀ {i j k} → Progression B i j k → Survives B i j k
progression⇒survives {i = i} (u , u∈ , e₁ , e₂) =
  (u , u∈ , e₁) , (u , u∈ , e₂) ,
  (u , u∈ , trans (outer-gap e₁ e₂) (cong (i +_) (sym (double u))))

survives⇔progression : ∀ {i j k} → ProgressionFree B → Survives B i j k ⇔ Progression B i j k
survives⇔progression pf = mk⇔ (survives⇒progression pf) progression⇒survives

-- Each start i and common step u ∈ B gives a surviving triple.
survivor : ∀ i {u} → B u → Survives B i (i + u) (i + u + u)
survivor i {u} u∈ = progression⇒survives (u , u∈ , refl , refl)

------------------------------------------------------------------------
-- One pair determines a progression

first-pair : ∀ {i j k k′} → Progression B i j k → Progression B i j k′ → k ≡ k′
first-pair {i = i} {j = j} (u , _ , e₁ , e₂) (u′ , _ , e₁′ , e₂′) =
  trans e₂ (trans (cong (j +_) (+-cancelˡ-≡ i u u′ (trans (sym e₁) e₁′))) (sym e₂′))

second-pair : ∀ {i i′ j k} → Progression B i j k → Progression B i′ j k → i ≡ i′
second-pair {i = i} {i′ = i′} {j = j} (u , _ , e₁ , e₂) (u′ , _ , e₁′ , e₂′) =
  +-cancelʳ-≡ u i i′
    (trans (sym e₁) (trans e₁′ (cong (i′ +_) (sym (+-cancelˡ-≡ j u u′ (trans (sym e₂) e₂′))))))

outer-pair : ∀ {i j j′ k} → Progression B i j k → Progression B i j′ k → j ≡ j′
outer-pair {i = i} (u , _ , e₁ , e₂) (u′ , _ , e₁′ , e₂′) =
  trans e₁ (trans (cong (i +_) u≡u′) (sym e₁′))
  where
  u≡u′ = halve (+-cancelˡ-≡ i _ _ (trans (sym (outer-gap e₁ e₂)) (outer-gap e₁′ e₂′)))

------------------------------------------------------------------------
-- One pair determines a surviving triple

survivor-first : ∀ {i j k k′} → ProgressionFree B →
                 Survives B i j k → Survives B i j k′ → k ≡ k′
survivor-first pf s s′ = first-pair (survives⇒progression pf s) (survives⇒progression pf s′)

survivor-second : ∀ {i i′ j k} → ProgressionFree B →
                  Survives B i j k → Survives B i′ j k → i ≡ i′
survivor-second pf s s′ = second-pair (survives⇒progression pf s) (survives⇒progression pf s′)

survivor-outer : ∀ {i j j′ k} → ProgressionFree B →
                 Survives B i j k → Survives B i j′ k → j ≡ j′
survivor-outer pf s s′ = outer-pair (survives⇒progression pf s) (survives⇒progression pf s′)

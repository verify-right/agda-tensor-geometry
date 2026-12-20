{-# OPTIONS --safe --without-K #-}
-- A common bound on the binomial summands bounds their sum: (x+y)^n ≤ (n+1)·U.
--
-- Setting. R is a commutative semiring whose carrier also carries a preorder ≲,
-- reflexive and transitive, extending ≈ (`≈⇒≲`), with + monotone (`+-mono-≲`).
-- These are the weakest properties making "≤" meaningful on sums in R; no
-- antisymmetry, decidability or compatibility with * is assumed.
--
-- Result (`binomial-bound`). If U bounds every one of the n+1 nonnegative summands
-- of the binomial expansion, `binomialTerm x y n i ≲ U` for all i : Fin (suc n), then
--     (x + y) ^ n ≲ (suc n) × U,
-- where `(suc n) × U` is the (n+1)-fold sum of U (`Algebra.Properties.Semiring.Mult`).
-- The proof sums `sum-bound`, a plain induction bounding any sum of m terms, each ≲ U,
-- by m × U, against `Algebra.Properties.CommutativeSemiring.Binomial.theorem`
-- (standard library), which identifies (x+y)^n with the sum of the n+1 terms
-- `binomialTerm x y n i` — the summands W1 (`Arithmetic.WordMass.degree-term`)
-- identified with the weighted word masses grouped by degree.
--
-- Maximizing-index version (`binomial-bound-max`). When ≲ is total — a decidable
-- total order's defining extra property over a preorder, `∀ x y → x ≲ y ⊎ y ≲ x` — the
-- n+1 summands have a maximizing index directly: an explicit argmax over the nonempty
-- finite index set Fin (suc n) produces i★ with binomialTerm x y n i ≲ binomialTerm x y n i★
-- for every i, so `binomial-bound` applies with U = binomialTerm x y n i★ and no separate
-- upper-bound hypothesis.
--
-- Source. Eto, "The integers we thought we knew: Arithmetic tensor geometry through
-- the proofs of Alpöge and OpenAI", arXiv:2612.04265v1, https://arxiv.org/abs/2612.04265v1,
-- Theorem 3.5. The grouping identity is `Arithmetic.WordMass.degree-term`; this module
-- adds only the elementary bound on a sum of boundedly many nonnegative terms, which Eto's
-- Theorem 3.5 uses to bound (x+y)^n by (n+1) times its largest group. Not a port of a
-- formalized source: the bounding step is standard and not separately numbered there.
open import Algebra.Bundles using (CommutativeSemiring)
open import Relation.Binary.Core using (Rel)

module Arithmetic.LargestGroup
  {c ℓ} (R : CommutativeSemiring c ℓ)
  {ℓ₂} (_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ₂)
  (≲-refl  : ∀ {x} → x ≲ x)
  (≲-trans : ∀ {x y z} → x ≲ y → y ≲ z → x ≲ z)
  (≈⇒≲     : ∀ {x y} → CommutativeSemiring._≈_ R x y → x ≲ y)
  (+-mono-≲ : ∀ {x x′ y y′} → x ≲ x′ → y ≲ y′ → (CommutativeSemiring._+_ R x y) ≲ (CommutativeSemiring._+_ R x′ y′))
  where

open CommutativeSemiring R hiding (zero; refl; trans)

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Function.Base using (_∘_)
open import Data.Vec.Functional using (Vector)

open import Algebra.Properties.Semiring.Exp semiring using (_^_)
open import Algebra.Properties.Semiring.Mult semiring using (_×_)
open import Algebra.Properties.Semiring.Sum semiring using (sum)
open import Algebra.Properties.CommutativeSemiring.Binomial R using (binomialTerm; binomialExpansion; theorem)

------------------------------------------------------------------------
-- A sum of m terms, each ≲ a common bound U, is ≲ m copies of U.

sum-bound : ∀ {m} (f : Vector Carrier m) (U : Carrier) → (∀ i → f i ≲ U) → sum f ≲ (m × U)
sum-bound {zero}  f U h = ≲-refl
sum-bound {suc m} f U h = +-mono-≲ (h zero) (sum-bound (f ∘ suc) U (h ∘ suc))

------------------------------------------------------------------------
-- A common bound on the n+1 binomial summands bounds (x+y)^n.

binomial-bound : ∀ n (x y U : Carrier) →
                  (∀ (i : Fin (suc n)) → binomialTerm x y n i ≲ U) →
                  ((x + y) ^ n) ≲ ((suc n) × U)
binomial-bound n x y U h =
  ≲-trans (≈⇒≲ (theorem n x y)) (sum-bound (binomialTerm x y n) U h)

------------------------------------------------------------------------
-- The maximizing-index version: over a decidable total order, the largest of the
-- n+1 summands may be read off directly as the bound, with no separate hypothesis.

module MaxIndex (total : ∀ x y → (x ≲ y) ⊎ (y ≲ x)) where

  -- An explicit argmax over a nonempty finite index set: the maximizing index of f,
  -- together with a proof that every value of f is ≲ the value at that index.
  argmax : ∀ {m} (f : Vector Carrier (suc m)) → Σ (Fin (suc m)) (λ i⋆ → ∀ j → f j ≲ f i⋆)
  argmax {zero}  f = zero , λ { zero → ≲-refl }
  argmax {suc m} f with argmax {m} (f ∘ suc)
  ... | i⋆ , bound with total (f zero) (f (suc i⋆))
  ...   | inj₁ f0≲fi⋆ = suc i⋆ , λ { zero → f0≲fi⋆ ; (suc j) → bound j }
  ...   | inj₂ fi⋆≲f0 = zero , λ { zero → ≲-refl ; (suc j) → ≲-trans (bound j) fi⋆≲f0 }

  -- The largest of the n+1 binomial summands bounds (x+y)^n, with no separate
  -- upper-bound hypothesis: U = binomialTerm x y n i⋆ for the maximizing index i⋆.
  binomial-bound-max : ∀ n (x y : Carrier) →
                        Σ (Fin (suc n)) (λ i⋆ → ((x + y) ^ n) ≲ ((suc n) × binomialTerm x y n i⋆))
  binomial-bound-max n x y with argmax (binomialTerm x y n)
  ... | i⋆ , bound = i⋆ , binomial-bound n x y (binomialTerm x y n i⋆) bound

{-# OPTIONS --safe --without-K #-}
-- The catalytic order on tensors with at least one leg.  X is nonzero when it restricts to the
-- unit tensor 𝟙 (a tensor over a field is nonzero exactly then, as it has a nonzero entry); the
-- hypotheses of `Algebra.CatalyticOrder.Nonzero` hold:
--   𝟙 is nonzero; a product of nonzero tensors is nonzero (𝟙 ⊗ 𝟙 ≃ 𝟙); X ⊕ Y ≥ X, so X ⊕ Y is nonzero when X is
--   (`restricts-D-proj`, which needs a leg: without legs X ⊕ Y is the sum of two scalars).
-- Hence `Cat X Y`, the existence of a nonzero C with X ⊗ C ≳ Y ⊗ C, follows from X^(m+1) ≳ Y^(m+1) and
-- X nonzero (`cat-of-power`), and Cat is reflexive and transitive.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; suc)
module Arithmetic.TensorCatalystNonzero {c ℓ} (R : CommutativeSemiring c ℓ) (m : ℕ) where

open import Level using (_⊔_)
open import Tensor.Restriction R using (restricts-refl; restricts-trans)
open import Arithmetic.TensorKronLaws R using (restricts-K)
open import Arithmetic.TensorDirectLaws R using (restricts-D-proj)
open import Arithmetic.TensorRestrictionSemiring R (suc m)
open import Arithmetic.TensorCatalyst R (suc m) using (monotone)
import Algebra.CatalyticOrder as CO
private module S = CommutativeSemiring tensorSemiring

NZ : PTensor → Set (c ⊔ ℓ)
NZ X = X ≳ 𝟙

open CO tensorSemiring _≳_ using (module Nonzero)

NZ-* : ∀ {X Y} → NZ X → NZ Y → NZ (X ⊗ Y)
NZ-* hx hy = restricts-trans (restricts-K hx hy) (forth (S.*-identityʳ 𝟙))

NZ-+ˡ : ∀ {X Y} → NZ X → NZ (X ⊕ Y)
NZ-+ˡ {X} {Y} hx = restricts-trans (restricts-D-proj (shape X) (shape Y) (tensor X) (tensor Y)) hx

open Nonzero monotone NZ (restricts-refl (tensor 𝟙)) NZ-* NZ-+ˡ public

{-# OPTIONS --safe --without-K #-}
-- Placements of the five sites of the weighted square from the four vertex sites.
--
-- The centre O is adjoined after the vertex legs (`last5`, the source and the pairs of
-- Eto, The Integers We Thought We Knew, Theorem 7.8) or before them (`first5`, the radial star).
-- Both restrict to the vertex placement `y4`: `first5 ∘ suc` is `y4` by computation and
-- `last5 ∘ skip` is `y4` pointwise.  `fam y` places y at five legs, `y4` at four legs and the
-- site `oc` at every other leg count, so one placement family prices tensors of every shape.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareSitePlacement {c ℓ} (R : CommutativeSemiring c ℓ) where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (_∷_; [])
import Relation.Binary.PropositionalEquality as E
open import Arithmetic.SquareStarOrder R using (Site)
open import Arithmetic.SquarePriceTransport R using (skip)

module Placement (y4 : Fin 4 → Site) (oc : Site) where

  last5 first5 : Fin 5 → Site
  last5 zero = y4 zero
  last5 (suc zero) = y4 (suc zero)
  last5 (suc (suc zero)) = y4 (suc (suc zero))
  last5 (suc (suc (suc zero))) = y4 (suc (suc (suc zero)))
  last5 (suc (suc (suc (suc zero)))) = oc
  first5 zero = oc
  first5 (suc k) = y4 k

  fam : (Fin 5 → Site) → ∀ n → Fin n → Site
  fam y 4 = y4
  fam y 5 = y
  fam y n = λ _ → oc

  -- The vertex legs of the centre-last placement are y4: the placement of
  -- `Placed.Adjoin.at-end-4` is y4 pointwise.
  last5-skip : ∀ d₀ d₁ d₂ d₃ k → last5 (skip (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) [] k) E.≡ y4 k
  last5-skip _ _ _ _ zero = E.refl
  last5-skip _ _ _ _ (suc zero) = E.refl
  last5-skip _ _ _ _ (suc (suc zero)) = E.refl
  last5-skip _ _ _ _ (suc (suc (suc zero))) = E.refl

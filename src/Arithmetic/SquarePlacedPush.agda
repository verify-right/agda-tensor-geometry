{-# OPTIONS --safe --without-K #-}
-- `end4` and `front4` of `Arithmetic.SquarePlacedValue` from the push law of a placed price.
--
-- T. Eto, *The Integers We Thought We Knew*, v1, Definition 3.2 (law (push)) and §7.2 (T1),
-- https://hexagonmath.org/pdf/2612.04265v1#page=9 : for the inclusion h of the legs of T into the
-- legs of h∗T, F(h∗T; y′) = F(T; y′ ∘ h).
--
-- front4  F y4 T ≤ F first5 (extend T): the push law at the front, read in the direction of
--         `Arithmetic.SquareFrontPush`.  The placement `first5 ∘ suc` is `y4` by computation.
-- end4    F last5 (splice T) ≤ F y4 T: the end instance of `Placed.Adjoin`.  Its placement is
--         `last5 ∘ skip`, equal to `y4` only pointwise (`last5-skip`), so the price must respect
--         pointwise equal placements, `ext`.  Every price defined by looking up its placement does;
--         it is not a law of Eto's preflats, only a consequence of treating placements as functions.
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquarePlacedPush {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R using (0#; _≈_)
open import Data.Fin.Base using (Fin)
open import Data.List.Base using (List; length; _∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)
open import Tensor.Finite R using (Tensor)
open import Arithmetic.StarRestriction R using (extend)
open import Arithmetic.SquarePriceTransport R using (splice; module Placed)
open import Arithmetic.SquareStarOrder R using (Site)
open import Arithmetic.SquareSitePlacement R using (module Placement)
import Arithmetic.SquareFrontPush R as Front

module Prices {v o} {V : Set v} (_≤_ : V → V → Set o)
  (≤-refl : ∀ {x} → x ≤ x) (≤-trans : ∀ {x y z} → x ≤ y → y ≤ z → x ≤ z)
  (F : ∀ {ds} → (Fin (length ds) → Site) → Tensor ds → V)
  (y4 : Fin 4 → Site) (oc : Site) where

  open Placement y4 oc using (last5; first5; last5-skip)

  module _
    (ext : ∀ {ds} {y y′ : Fin (length ds) → Site} (T : Tensor ds) →
      (∀ k → y k ≡ y′ k) → F y T ≤ F y′ T)
    (adj : Placed.End4 _≤_ ≤-refl ≤-trans F) where

    end4 : ∀ {d₀ d₁ d₂ d₃} (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])) i → ¬ (T i ≈ 0#) →
      F last5 (splice (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ []) [] T) ≤ F y4 T
    end4 {d₀} {d₁} {d₂} {d₃} T i nz =
      ≤-trans (Placed.End4.at-end-4 adj T i nz last5) (ext T (last5-skip d₀ d₁ d₂ d₃))

  -- The push law with the order reversed, as in `Arithmetic.SquareFrontPush`.
  open Front.Front _≤_ ≤-refl ≤-trans F using (Push; front)

  front4 : Push → ∀ {d₀ d₁ d₂ d₃} (T : Tensor (d₀ ∷ d₁ ∷ d₂ ∷ d₃ ∷ [])) i → ¬ (T i ≈ 0#) →
    F y4 T ≤ F first5 (extend T)
  front4 push T i nz = front push T i nz first5

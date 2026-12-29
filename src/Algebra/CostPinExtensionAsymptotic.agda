{-# OPTIONS --safe --without-K #-}
-- Pin extension for asymptotic prices: the hypotheses of Algebra.CostPSaturation hold for
-- Algebra.AsymptoticCostRelation.asymptoticCost on any Strassen-preordered commutative
-- semiring, with no further assumption on the base class κ.
module Algebra.CostPinExtensionAsymptotic where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder)
open import Algebra.AsymptoticCostRelation using (asymptoticCost)
open import Relation.Binary.Core using (Rel)

module _ {c ℓ ℓ′} (R : CommutativeSemiring c ℓ) {_≲_ : Rel (CommutativeSemiring.Carrier R) ℓ′}
         (S : IsStrassenPreorder R _≲_) (κ : CommutativeSemiring.Carrier R) where
  open CommutativeSemiring R using (*-commutativeMonoid)
  open import Algebra.CostPinExtension *-commutativeMonoid (asymptoticCost R S κ) public

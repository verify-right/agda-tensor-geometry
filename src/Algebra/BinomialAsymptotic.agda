{-# OPTIONS --safe --without-K #-}
-- A quadratic border overhead gives the unscaled comparison.
-- The two proofs use different finite information at each block
-- length. Transport uses a window. The grid uses activity and one row.
module Algebra.BinomialAsymptotic where

open import Algebra.Bundles using (CommutativeSemiring)
open import Algebra.StrassenPreorder using (IsStrassenPreorder; pow; natCast)
open import Algebra.BinomialBlock using (cost; binomial-block)
open import Algebra.BinomialGrid using (grid-block)
open import Algebra.AsymptoticComparison using (AsymptoticLe)
open import Algebra.AsymptoticDiagonal using (catalytic-diagonal)
import Data.Nat.Base as Nat
open import Relation.Binary.Core using (Rel)

module _ {c ℓ p} (R : CommutativeSemiring c ℓ)
    {_≲_ : Rel (CommutativeSemiring.Carrier R) p}
    (S : IsStrassenPreorder R _≲_) (least : ∀ a → CommutativeSemiring.0# R ≲ a)
    (X : CommutativeSemiring.Carrier R) (h : Nat.ℕ)
    (rows : ∀ i → pow R X i ≲ natCast R (2 Nat.^ i Nat.* cost h i)) where
  open CommutativeSemiring R
  open IsStrassenPreorder S
  private
    _≲ₐ_ = AsymptoticLe R isPreorder mul-mono
    U = natCast R 2 + X

  abstract
    transport-limit : (X * X) ≲ₐ U
    transport-limit = catalytic-diagonal R S (X * X) U
      (λ m _ → binomial-block R S least X h rows m)

    grid-limit : 1# ≲ X → (X * X) ≲ₐ U
    grid-limit active = catalytic-diagonal R S (X * X) U
      (λ m _ → grid-block R S least X active h rows m)

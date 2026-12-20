{-# OPTIONS --safe --without-K #-}
-- A.3 never queries the empty set. Giving it price 2 and every
-- nonempty set price 1 leaves copying valid but breaks the disjoint case.
module Arithmetic.IntersectingExample where

open import Arithmetic.Intersecting {4} using (module Prices)
open import Arithmetic.LinearOverheadExample using (counts)
open import Data.Nat.Base using (ℕ; _+_; _≤_; z≤n; s≤s)
import Data.Nat.Properties as N
open import Data.Fin.Subset
open import Data.Fin.Subset.Properties using (nonempty?; p⊆p∪q)
open import Data.Product.Base using (_,_)
open import Data.Vec.Base using ([]; _∷_; here)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (yes; no; ¬_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  price : Subset 4 → ℕ
  price A with nonempty? A
  ... | yes _ = 1
  ... | no _ = 2

  one : ∀ A → Nonempty A → price A ≡ 1
  one A hit with nonempty? A
  ... | yes _ = refl
  ... | no empty = ⊥-elim (empty hit)

  module P = Prices N.+-0-commutativeMonoid _≤_ N.≤-reflexive N.≤-trans N.+-mono-≤ price

  copy : P.Copying
  copy I J z (w , hit) sub out
    rewrite one I (w , hit) | one J (w , sub hit)
      | one (I ∪ ⁅ z ⁆) (w , p⊆p∪q ⁅ z ⁆ hit)
      | one (J ∪ ⁅ z ⁆) (w , p⊆p∪q ⁅ z ⁆ (sub hit)) = N.≤-refl

  A B C : Subset 4
  A = inside ∷ inside ∷ outside ∷ outside ∷ []
  B = inside ∷ outside ∷ inside ∷ inside ∷ []
  C = outside ∷ outside ∷ inside ∷ inside ∷ []

-- Two fresh sites are adjoined to A.
overlapping : price (A ∪ B) + price (A ∩ B) ≤ price A + price B
overlapping = P.from-copying counts (λ _ _ → z≤n) copy A B (_ , here)

disjoint : ¬ (price (A ∪ C) + price (A ∩ C) ≤ price A + price C)
disjoint (s≤s (s≤s ()))

{-# OPTIONS --safe --without-K #-}
-- A finite test for the degree search. Price a wire with r letters
-- at r−1 units. This tests the selection independently of the log law.
module Arithmetic.DegreePriceExample where

open import Data.Nat.Base using (ℕ; _≤_; _+_; pred; z≤n; suc)
import Data.Nat.Properties as N
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.DegreePrice using (module Costs)

private
  module C = Costs N.+-0-commutativeMonoid _≤_ N.≤-reflexive N.≤-trans N.+-mono-≤
  compare : ∀ a b → (a ≤ b + 0) ⊎ (b ≤ a + 0)
  compare a b rewrite N.+-identityʳ a | N.+-identityʳ b = N.≤-total a b

  module Four = C.Exterior 2 pred refl 0 0 0 z≤n compare
  module Two = C.Exterior 0 pred refl 0 0 0 z≤n compare

central : suc (proj₁ (Four.degree z≤n z≤n)) ≡ 2
central = refl

only-interior : suc (proj₁ (Two.degree z≤n z≤n)) ≡ 1
only-interior = refl

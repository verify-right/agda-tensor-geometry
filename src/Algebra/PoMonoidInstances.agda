{-# OPTIONS --safe --without-K #-}
-- Instances of `Algebra.PoMonoid`: the integers, and componentwise products.
--
-- The product of two partially ordered monoids with the componentwise order is partially but not totally
-- ordered: (1,0) and (0,1) are incomparable. A payoff in G × H is a pair of payoffs, one for each of two
-- stability conditions, and its zero set is the set where both are zero (`pair-zero`).
module Algebra.PoMonoidInstances where

open import Level using (_⊔_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (ℤ; +_; 0ℤ) renaming (_≤_ to _≤ᶻ_; _+_ to _+ᶻ_)
import Data.Integer.Properties as ZP
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
open import Algebra.PoMonoid

ℤ-po : PoMonoid _ _
ℤ-po = record
  { Carrier = ℤ ; _≤_ = _≤ᶻ_ ; _+_ = _+ᶻ_ ; ε = 0ℤ
  ; ≤-trans = ZP.≤-trans ; antisym = ZP.≤-antisym
  ; +-monoˡ = λ z p → ZP.+-monoˡ-≤ z p ; +-monoʳ = λ z p → ZP.+-monoʳ-≤ z p
  ; identityˡ = ZP.+-identityˡ ; identityʳ = ZP.+-identityʳ }

_×-po_ : ∀ {g₁ ℓ₁ g₂ ℓ₂} → PoMonoid g₁ ℓ₁ → PoMonoid g₂ ℓ₂ → PoMonoid (g₁ ⊔ g₂) (ℓ₁ ⊔ ℓ₂)
G ×-po H = record
  { Carrier = G.Carrier × H.Carrier
  ; _≤_ = λ x y → proj₁ x G.≤ proj₁ y × proj₂ x H.≤ proj₂ y
  ; _+_ = λ x y → proj₁ x G.+ proj₁ y , proj₂ x H.+ proj₂ y
  ; ε = G.ε , H.ε
  ; ≤-trans = λ p q → G.≤-trans (proj₁ p) (proj₁ q) , H.≤-trans (proj₂ p) (proj₂ q)
  ; antisym = λ p q → PE.cong₂ _,_ (G.antisym (proj₁ p) (proj₁ q)) (H.antisym (proj₂ p) (proj₂ q))
  ; +-monoˡ = λ z p → G.+-monoˡ (proj₁ z) (proj₁ p) , H.+-monoˡ (proj₂ z) (proj₂ p)
  ; +-monoʳ = λ z p → G.+-monoʳ (proj₁ z) (proj₁ p) , H.+-monoʳ (proj₂ z) (proj₂ p)
  ; identityˡ = λ x → PE.cong₂ _,_ (G.identityˡ (proj₁ x)) (H.identityˡ (proj₂ x))
  ; identityʳ = λ x → PE.cong₂ _,_ (G.identityʳ (proj₁ x)) (H.identityʳ (proj₂ x)) }
  where
  module G = PoMonoid G
  module H = PoMonoid H

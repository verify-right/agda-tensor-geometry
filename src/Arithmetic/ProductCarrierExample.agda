{-# OPTIONS --safe --without-K #-}
-- The carrier of `Arithmetic.ProductCarrier` meets the order hypotheses of `Arithmetic.SquarePlacedWire`
-- and `Arithmetic.LinearOverhead`: Archimedean property, a power charge, and a multiplicative unit price.
module Arithmetic.ProductCarrierExample where

open import Data.Nat.Base using (ℕ; zero; suc; _*_; _≤_; z≤n; s≤s)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Data.Nat.Properties using (≤-reflexive; ≤-trans)
open import Arithmetic.ProductCarrier
import Arithmetic.LinearOverhead M _≤_ ≤-reflexive ≤-trans ∙-mono as L
  using (Archimedean; Grouping)

-- The hypotheses `arch`, `charge`, `group`, `floor` of `SquarePlacedWire.Prices`, with four rank factors.
archimedean : L.Archimedean
archimedean = arch

charge₄ : ℕ → ℕ
charge₄ = charge 4

group₄ : L.Grouping charge₄
group₄ = charge-group 4

floor₄ : 0 ≤ charge₄ 0
floor₄ = z≤n

-- Ranks 2 and 3 multiply to rank 6: ι 2 ∙ ι 3 = ι 6, that is 1 ∙ 2 = 5.
six : ι 2 ∙ ι 3 ≡ ι 6
six = refl

-- Copying an alphabet of size 2 costs 2⁴ = 16, stored as 15.
sixteen : charge₄ 1 ≡ 15
sixteen = refl

-- The unit price k ↦ ι (suc k) = k is grouping and monotone.
unit-grouping : L.Grouping (λ k → ι (suc k))
unit-grouping = unit-group

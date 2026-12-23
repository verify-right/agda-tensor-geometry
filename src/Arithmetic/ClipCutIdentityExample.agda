{-# OPTIONS --safe --without-K #-}
-- The triangle of Arithmetic.ClipPerimeterExample with taxicab lengths:
-- kept piece of perimeter 4, cut-off piece of perimeter 6, original of
-- perimeter 8 and chord of length 1, so that 4/2 + 6/2 = 8/2 + 1.
module Arithmetic.ClipCutIdentityExample where

open import Arithmetic.ClipCutIdentity
open import Arithmetic.ClipDecomp
open import Arithmetic.ClipDecompExample using (cases; n)
open import Arithmetic.Halving using (ℚ-distrib)
open import Arithmetic.L1Length
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

values : ∀ {u c p D U} → ClipCases u c p D U → (ℚ × ℚ) × (ℚ × ℚ)
values (cut _ X) = (proj₁ r , proj₁ (proj₂ r)) , (proj₁ (proj₂ (proj₂ r)) , proj₁ (proj₂ (proj₂ (proj₂ r))))
  where r = clip-width-identity ℚ-group ℓ¹ ℚ-scaling ℚ-distrib ℓ¹-homogeneous ℓ¹-total X
values _ = (0ℚ , 0ℚ) , (0ℚ , 0ℚ)

check : values cases ≡ ((n 4 , n 6) , (n 8 , n 1))
check = refl

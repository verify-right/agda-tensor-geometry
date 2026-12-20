{-# OPTIONS --safe --without-K #-}
-- Computed instance of `Arithmetic.SquareLeadingTerm` over ℚ, reusing the node fixture of
-- `Arithmetic.SquareFilterPairExample` (nodes 0, …, 4, n = 1, centre row 2) with the constant weight 1.
-- With n = 1 the leading degree is 6n² = 6.
module Arithmetic.SquareLeadingTermExample where

open import Data.Nat.Base using (ℕ)
open import Data.Nat.Properties using (_≤?_)
open import Data.Product.Base using (_×_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing; *-identityˡ)
open import Arithmetic.SquareFilterPairExample using (nodes; sep; centre)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight)
open import Arithmetic.SquareLeadingTerm using (module Leading)

one : Weight (ℕ × ℕ)
one = record { entry = λ _ → 1ℚ ; inverse = λ _ → 1ℚ ; *-inverse = λ _ → *-identityˡ 1ℚ }

-- Output labels h = k = 1, v₂ = u₂ = 0, u₁ = 0; v₁ = 0 (equal deltas) or v₁ = 1 (unequal).
module Equal   = Leading.Coefficients +-*-commutativeRing nodes sep 1 centre refl (from-yes (5 ≤? 5)) one
  1 0 0 1 0 0 (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1))
module Unequal = Leading.Coefficients +-*-commutativeRing nodes sep 1 centre refl (from-yes (5 ≤? 5)) one
  1 1 0 1 0 0 (from-yes (1 ≤? 1)) (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1))

-- Normalized coefficients: degree 6 carries δ(v₁, v₂) · δ(u₁, u₂); degree 5 vanishes.
equal-leading : Equal.coefficient 6 ≡ 1ℚ
equal-leading = refl

unequal-leading : Unequal.coefficient 6 ≡ 0ℚ
unequal-leading = refl

equal-below : Equal.coefficient 5 ≡ 0ℚ
equal-below = refl

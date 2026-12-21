{-# OPTIONS --safe --without-K #-}
-- Five nodes, n = 1, constant weight 1, equal output labels. The polynomial
-- ε⁶ agrees with the filtered sum through degree 6, so its Lead value is 1.
module Arithmetic.SquareLeadingActionExample where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; s≤s)
open import Data.Nat.Properties using (_≤?_)
open import Data.Product.Base using (_×_)
open import Relation.Nullary.Decidable using (from-yes)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing; *-identityˡ)
open import Data.List.Base using (_∷_; [])
open import Arithmetic.SquareFilterPairExample using (nodes; sep; centre)
open import Arithmetic.SquareWeights +-*-commutativeRing using (Weight)
open import Arithmetic.SquareLeadingTerm using (module Leading)
open import Arithmetic.SquareLeadingAction +-*-commutativeRing
open import Polynomial.ListRing +-*-commutativeRing using (coeff)

one : Weight (ℕ × ℕ)
one = record { entry = λ _ → 1ℚ ; inverse = λ _ → 1ℚ ; *-inverse = λ _ → *-identityˡ 1ℚ }

poly : _
poly = 0ℚ ∷ 0ℚ ∷ 0ℚ ∷ 0ℚ ∷ 0ℚ ∷ 0ℚ ∷ 1ℚ ∷ []

open module Eq = Leading.Coefficients +-*-commutativeRing nodes sep 1 centre refl
  (from-yes (5 ≤? 5)) one
  1 0 0 1 0 0
  (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1))
  (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1))
  using (coefficient)

upto : ∀ e → e ≤ 6 → coeff poly e ≡ coefficient e
upto zero _ = refl
upto (suc zero) _ = refl
upto (suc (suc zero)) _ = refl
upto (suc (suc (suc zero))) _ = refl
upto (suc (suc (suc (suc zero)))) _ = refl
upto (suc (suc (suc (suc (suc zero))))) _ = refl
upto (suc (suc (suc (suc (suc (suc zero)))))) _ = refl
upto (suc (suc (suc (suc (suc (suc (suc _))))))) (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s ()))))))

open Agree nodes sep 1 centre refl (from-yes (5 ≤? 5)) one
  1 0 0 1 0 0
  (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1))
  (from-yes (1 ≤? 1)) (from-yes (0 ≤? 1)) (from-yes (0 ≤? 1))
  poly upto

low : coeff poly 0 ≡ 0ℚ
low = refl

high : coeff poly 6 ≡ 1ℚ
high = refl

held = matched

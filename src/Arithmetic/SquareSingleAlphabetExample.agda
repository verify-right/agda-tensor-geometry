{-# OPTIONS --safe --without-K #-}
-- The single-alphabet comparison at n = 0 over ℚ with the constant price 0 and W = 0.
-- It tests that the hypotheses of the three links fit together; the price is not the
-- price of the paper.  One node, q = 1, L = length as = 1 = 4·1 − 3.
module Arithmetic.SquareSingleAlphabetExample where

open import Data.Fin.Base using () renaming (zero to fzero)
open import Data.Nat.Base using (zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; +-mono-≤; +-0-commutativeMonoid)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
open import Data.Rational.Properties using (+-*-commutativeRing; 1≢0; p*q≡0⇒p≡0∨q≡0)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Relation.Nullary using (¬_)
open import Algebra.Properties.CommutativeMonoid.Mult +-0-commutativeMonoid using (_×_)
open import Arithmetic.LinearOverheadExample using (counts; charge; groups)
open import Arithmetic.SquareTargetLeadExample using (as; sep; w)
import Arithmetic.SquarePriceTransport as T
open import Arithmetic.SquareSingleAlphabet +-0-commutativeMonoid _≤_
  ≤-reflexive ≤-trans +-mono-≤ +-*-commutativeRing 1≢0

times-zero : ∀ n → n × 0 ≡ 0
times-zero zero = refl
times-zero (suc n) rewrite times-zero n = refl

open Prices counts charge groups z≤n (λ _ → 0)
  (λ _ _ → ≤-reflexive refl)
  (λ _ k _ → ≤-reflexive (times-zero (suc k)))
  (λ _ k → ≤-reflexive (sym (times-zero (suc k))))
  (λ _ _ → z≤n)

open At (λ _ _ _ _ _ _ _ → ≤-reflexive refl) (λ _ _ _ _ _ _ _ → ≤-reflexive refl)
  (record { splice-price = λ _ _ _ _ _ _ → ≤-reflexive refl })
  (λ _ → 0) (λ _ _ _ _ → ≤-reflexive refl) (λ _ _ → z≤n)
  as sep 0 fzero refl (s≤s z≤n) w
  (λ x y eq → p*q≡0⇒p≡0∨q≡0 {x} {y} eq) fzero fzero 1≢0 refl

-- 0 + 0 ≤ 0 + 0 with L = 1 = 4·1 − 3.
cost : 0 ≤ 0
cost = Wires.single-alphabet (≤-reflexive refl)

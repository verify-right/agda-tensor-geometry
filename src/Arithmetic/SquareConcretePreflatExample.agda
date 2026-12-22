{-# OPTIONS --safe --without-K #-}
-- The comparison at n = 0 over ℚ. One node, centre index 0. The additive
-- price is the constant 0, so the instantiated inequality is 0 ≤ 0.
-- The action polynomial is not evaluated.
module Arithmetic.SquareConcretePreflatExample where

open import Data.Fin.Base using () renaming (zero to fzero)
open import Data.Nat.Base using (zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; +-mono-≤; +-0-commutativeMonoid)
open import Data.Rational.Properties using (+-*-commutativeRing; 1≢0; p*q≡0⇒p≡0∨q≡0)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Algebra.Properties.CommutativeMonoid.Mult +-0-commutativeMonoid using (_×_)
open import Arithmetic.LinearOverheadExample using (counts; charge; groups)
open import Arithmetic.SquareTargetLeadExample using (as; sep; w)
open import Arithmetic.SquareConcretePreflat +-0-commutativeMonoid _≤_
  ≤-reflexive ≤-trans +-mono-≤ +-*-commutativeRing 1≢0

times-zero : ∀ n → n × 0 ≡ 0
times-zero zero = refl
times-zero (suc n) rewrite times-zero n = refl

open Prices counts charge groups z≤n (λ _ → 0)
  (λ _ _ → ≤-reflexive refl)
  (λ _ k _ → ≤-reflexive (times-zero (suc k)))
  (λ _ k → ≤-reflexive (sym (times-zero (suc k))))
  (λ _ _ → z≤n)

-- ℚ has no zero divisors by Data.Rational.Properties.p*q≡0⇒p≡0∨q≡0.
open At as sep 0 fzero refl (s≤s z≤n) w
  (λ x y eq → p*q≡0⇒p≡0∨q≡0 {x} {y} eq)
  using (compared)

same : 0 ≤ 0
same = compared

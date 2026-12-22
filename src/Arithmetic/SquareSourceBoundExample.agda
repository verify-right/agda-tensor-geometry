{-# OPTIONS --safe --without-K #-}
-- The source bound at n = 0 over ℚ. One node, centre index 0, and the
-- additive price is the constant 0, so the instantiated inequality is
-- 0 ≤ 0. The nonzero hypothesis on the weight matrix entry is proved,
-- not assumed, by the single supplied coefficient of SquareTargetLeadExample.
module Arithmetic.SquareSourceBoundExample where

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
open import Arithmetic.SquareSourceBound +-0-commutativeMonoid _≤_
  ≤-reflexive ≤-trans +-mono-≤ +-*-commutativeRing 1≢0

-- w is the constant weight 1ℚ, so the (0,0) entry of the collapsed
-- centre matrix C is 1ℚ, apart from 0ℚ by 1≢0.
nz₀ : ¬ (1ℚ ≡ 0ℚ)
nz₀ = 1≢0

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
  fzero fzero nz₀
  using (bound)

same : 0 ≤ 0
same = bound

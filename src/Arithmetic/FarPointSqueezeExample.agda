{-# OPTIONS --safe --without-K #-}
-- Zero is the only nonnegative count that stays below one constant at every
-- positive multiple, including a bound that starts only after a threshold.
-- The comparison is LinearOverheadExample.counts, the same Archimedean fact.
module Arithmetic.FarPointSqueezeExample where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n)
import Data.Nat.Properties as NP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Algebra.Properties.CommutativeMonoid.Mult NP.+-0-commutativeMonoid using (_×_)
open import Arithmetic.LinearOverheadExample using (counts)
open import Arithmetic.FarPointSqueeze
  NP.+-0-commutativeMonoid _≤_ NP.≤-reflexive NP.≤-trans NP.+-mono-≤
  (λ {_} {_} {z} y≡z le → NP.≤-trans le (NP.≤-reflexive y≡z))
  NP.≤-antisym

times-zero : ∀ n → n × 0 ≡ 0
times-zero zero    = refl
times-zero (suc n) = trans (NP.+-identityˡ (n × 0)) (times-zero n)

at-zero : 0 ≡ 0
at-zero = squeeze counts 0 4 z≤n
  (λ i → NP.≤-trans (NP.≤-reflexive (times-zero (suc i))) z≤n)

past-three : 0 ≡ 0
past-three = squeeze-past counts 0 0 3 z≤n
  (λ k _ → NP.≤-reflexive (times-zero k))

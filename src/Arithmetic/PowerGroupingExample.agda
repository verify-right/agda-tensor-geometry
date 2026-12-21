{-# OPTIONS --safe --without-K #-}
module Arithmetic.PowerGroupingExample where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_; _*_; s≤s; z≤n)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverhead N.+-0-commutativeMonoid _≤_
  N.≤-reflexive N.≤-trans N.+-mono-≤
  using (Grouping)
open import Arithmetic.LinearOverheadExample using (charge; groups)
open import Arithmetic.PowerGrouping N.+-0-commutativeMonoid _≤_
  N.≤-reflexive N.≤-trans N.+-mono-≤

-- Nonempty length-2 words on two letters: B(2, 1) = 2^2 ∸ 1 = 3.
words : B 2 1 ≡ 3
words = refl

grouped : Grouping (λ n → charge (B 2 n))
grouped = powers charge 2 groups

-- 1 + 1 ≤ (1 + 1)(1 + 1), so one nonempty length-2 word costs at most 1 + 1.
pair : charge (B 2 1) ≤ charge (B 2 1) + charge (B 2 1)
pair = grouped 1 1 (s≤s (s≤s z≤n))

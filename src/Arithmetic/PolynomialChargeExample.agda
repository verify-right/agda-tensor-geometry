{-# OPTIONS --safe --without-K #-}
module Arithmetic.PolynomialChargeExample where

open import Data.Nat.Base using (ℕ; zero; suc; _≤_; _+_; _*_; z≤n)
import Data.Nat.Properties as N
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Properties.CommutativeMonoid.Mult N.+-0-commutativeMonoid using (_×_)
open import Arithmetic.LabelPower using (B)
open import Arithmetic.LinearOverheadExample using (counts; charge; groups)
open import Arithmetic.PolynomialCharge N.+-0-commutativeMonoid _≤_
  N.≤-reflexive N.≤-trans N.+-mono-≤

-- s = 4 and D = 0. The label count B(4, 0) is zero, so every repetition
-- is charged charge 0 = 0.
four-zero : B 4 0 ≡ 0
four-zero = refl

open At charge groups 4

bounded : ∀ k → k × 2 ≤ k × 2 + charge (B 4 (k * 0))
bounded k = N.m≤m+n (k × 2) (charge (B 4 (k * 0)))

same : 2 ≤ 2
same = remove counts 0 2 2 bounded

zero-charge : 0 ≤ charge 0
zero-charge = z≤n

positive : ∀ k → suc k × 2 ≤ suc k × 2 + charge (B 4 (suc k * 0))
positive k = N.m≤m+n (suc k × 2) (charge (B 4 (suc k * 0)))

same-positive : 2 ≤ 2
same-positive = from-positive zero-charge counts 0 2 2 positive

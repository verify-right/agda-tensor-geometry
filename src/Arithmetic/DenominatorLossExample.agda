{-# OPTIONS --safe --without-K #-}
-- Computed checks for `Arithmetic.DenominatorLoss`.
module Arithmetic.DenominatorLossExample where

open import Arithmetic.DenominatorLoss
open import Data.Integer.Base using (ℤ; +_)
open import Data.Nat.Base using (_≤_; z≤n; s≤s)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

------------------------------------------------------------------------
-- b = 2, q = 5, a = 3, g = 7: z = 2^5·7 = 224, a·z = 672 = 2^2·(2^3·21),
-- with witness h = a·g = 21.

2≤5 : 2 ≤ 5
2≤5 = s≤s (s≤s z≤n)

witness₁ : ℤ
witness₁ = proj₁ (denominator-loss 2 5 (+ 3) (+ 7) 2≤5)

check-witness₁ : witness₁ ≡ + 21
check-witness₁ = refl

------------------------------------------------------------------------
-- Boundary case b = q = 3.

witness-boundary : ℤ
witness-boundary = proj₁ (denominator-loss-boundary 3 (+ 4) (+ 5))

check-witness-boundary : witness-boundary ≡ + 20
check-witness-boundary = refl

------------------------------------------------------------------------
-- The sum lift, n = 2, b = 1, q = 3: a = (2, 3), g = (5, 1), so
-- z = (40, 8), a·z = (80, 24), Σ a·z = 104 = 2^1·(2^2·13) with
-- H = Σ a·g = 13.

a₂ g₂ : Fin 2 → ℤ
a₂ zero = + 2
a₂ (suc zero) = + 3
g₂ zero = + 5
g₂ (suc zero) = + 1

1≤3 : 1 ≤ 3
1≤3 = s≤s z≤n

witness-sum : ℤ
witness-sum = proj₁ (denominator-loss-sum 1 3 a₂ g₂ 1≤3)

check-witness-sum : witness-sum ≡ + 13
check-witness-sum = refl

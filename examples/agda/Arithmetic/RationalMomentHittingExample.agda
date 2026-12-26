{-# OPTIONS --safe --without-K #-}
-- Regression values for `Arithmetic.RationalMomentHitting`, by `refl`.
-- d = 3, one functional c = (0, 1, 0): value at s is s, so ker c contains the curve point of s = 0 only.
-- With N = 3 > 1·(3−1) scalars {0,1,2}, `hit-integer` returns the first scalar off the hyperplane, 1.
module Arithmetic.RationalMomentHittingExample where

open import Data.Nat.Base using (ℕ; zero; suc; z≤n; s≤s)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Product.Base using (_,_; proj₁)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ)
import Data.Rational.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.RationalMomentHitting using (hit-integer)
open import Arithmetic.MomentCurveHitting Data.Rational.Properties.+-*-commutativeRing Data.Rational.Properties._≟_ using (Nonzero)

c : Fin 3 → ℚ
c zero = 0ℚ
c (suc zero) = 1ℚ
c (suc (suc zero)) = 0ℚ

fs : Fin 1 → Fin 3 → ℚ
fs _ = c

nz : (j : Fin 1) → Nonzero (fs j)
nz _ = suc zero , (λ ())

witness : proj₁ (hit-integer fs nz 3 (s≤s (s≤s (s≤s z≤n)))) ≡ 1
witness = refl

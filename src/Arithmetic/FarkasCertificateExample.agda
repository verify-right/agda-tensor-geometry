{-# OPTIONS --safe --without-K #-}
-- The system  x ≤ 0  and  −x ≤ −1  over ℚ is infeasible.  Multipliers
-- (1, 1) give  Σ y f = 0  and  Σ y b = −1 < 0.
module Arithmetic.FarkasCertificateExample where

open import Arithmetic.FarkasCertificate
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _<_; _≤_; _/_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

cert : List (Row {ℚ})
cert = row (λ x → x) 0ℚ 1ℚ (Q.nonNegative⁻¹ 1ℚ)
     ∷ row (λ x → - x) (- 1ℚ) 1ℚ (Q.nonNegative⁻¹ 1ℚ) ∷ []

infeasible : ∀ x → Feasible cert x → ⊥
infeasible = farkas-sound cert lem (Q.negative⁻¹ (rhs cert))
  where lem : ∀ x → 1ℚ * x + (1ℚ * (- x) + 0ℚ) ≡ 0ℚ
        lem = solve-∀

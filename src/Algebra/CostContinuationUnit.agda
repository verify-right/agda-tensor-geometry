{-# OPTIONS --safe --without-K #-}
-- Congruence and the unit law for a continuation-valued rational cost.
--
-- Fix a commutative monoid, a cost relation C (Algebra.CostSaturation) and an
-- answer type A.  J is the continuation monad of Algebra.CostContinuation,
-- J X = (X → A) → A: Moggi, Notions of computation and monads, Information
-- and Computation 93 (1991), 55–92, https://doi.org/10.1016/0890-5401(91)90052-4.
-- Only congruence, the unit and upward closure of C are used.
--
--   H x r = ∀ δ > 0. J (C x (r + δ)).
--
-- x ≈ y and H x r give H y r: one bind applies CostRelation.cong and returns.
-- The monoid unit has continuation cost 0.  For δ > 0, 0 ≤ δ by nonNegative⁻¹
-- of pos⇒nonNeg, and the same steps as CostContinuationUp.slack-≤ give
-- 0 ≤ 0 + δ, so upward closure sends C ε 0 to C ε (0 + δ).  No excluded
-- middle or function extensionality is used.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)

module Algebra.CostContinuationUnit {c ℓ p ℓa}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (A : Set ℓa)
  where

open import Data.Rational.Base using (ℚ; _+_; 0ℚ; Positive; _≤_)
open import Data.Rational.Properties
  using (≤-refl; ≤-trans; ≤-reflexive; +-mono-≤; +-identityʳ
        ; nonNegative⁻¹; pos⇒nonNeg)
open import Level using () renaming (_⊔_ to _⊔ˡ_)
open import Relation.Binary.PropositionalEquality using () renaming (sym to ≡-sym)

open CommutativeMonoid M using (Carrier; _≈_; ε)
open CostRelation R using (C; cong; up; unit)
open import Algebra.CostContinuation A

private
  -- 0 ≤ 0 + δ for δ > 0, from 0 ≡ 0 + 0 and 0 ≤ δ.
  unit-slack : ∀ δ .{{_ : Positive δ}} → 0ℚ ≤ 0ℚ + δ
  unit-slack δ =
    ≤-trans (≤-reflexive (≡-sym (+-identityʳ 0ℚ)))
            (+-mono-≤ (≤-refl {0ℚ}) (nonNegative⁻¹ δ {{pos⇒nonNeg δ}}))

-- Continuation saturation of C at threshold r.
H : Carrier → ℚ → Set (p ⊔ˡ ℓa)
H x r = ∀ δ .{{_ : Positive δ}} → J (C x (r + δ))

-- Congruence in the monoid argument: bind, apply cong, return.
H-cong : ∀ {x y r} → x ≈ y → H x r → H y r
H-cong x≈y hx δ = bind (hx δ) (λ c → return (cong x≈y c))

-- The monoid unit has continuation cost zero.
H-unit : H ε 0ℚ
H-unit δ = return (up unit (unit-slack δ))

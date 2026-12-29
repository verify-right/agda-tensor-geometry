{-# OPTIONS --safe --without-K #-}
-- Two strict continuation lower bounds.
--
-- Fix a commutative monoid, a cost relation C (Algebra.CostSaturation),
-- an element D and a rational endpoint L. The answer type exhibits an
-- original cost of D strictly below L:
--
--   A = Σ u. (u < L) × C D u.
--
-- H is the continuation saturation of Algebra.CostContinuationUp,
--
--   H x r = ∀ δ > 0. J (C x (r + δ)),
--
-- where J X = (X → A) → A is the continuation monad of Moggi, Notions of
-- computation and monads, Information and Computation 93 (1991), 55–92,
-- https://doi.org/10.1016/0890-5401(91)90052-4.
--
--   LB_H x s = ∀ r < s. H x r → A.
--
-- This is not the non-strict inequality lower bound of
-- Algebra.CostSaturation. An element of H is used by handing it a positive
-- slack and a continuation from the raised cost.
--
-- `below` is LB_H D L. From r < L take δ = ½ · (L + (− r)). Then δ > 0 and
-- (r + δ) + δ = L, so r + δ < L. The continuation at δ returns the pair
-- (r + δ, r + δ < L, c) with c : C D (r + δ). That pair is an element of A.
-- No contradiction is used.
--
-- `unit-lb` assumes that every original cost of the monoid unit is at least
-- 0, and concludes LB_H ε 0. CostRelation.unit is only the availability
-- C ε 0; it is not this lower bound. The same half-gap from r < 0 gives
-- r + δ < 0, while the assumption gives 0 ≤ r + δ. Those two inequalities
-- are impossible, and ex falso produces A inside the continuation.
--
-- The gap arithmetic is the private half-gap of Algebra.CostSatLift.
-- No excluded middle, double-negation elimination, or function
-- extensionality is used. This is not a dichotomy, a pin, a bisection,
-- a readout, or a proof that a rule is valid.
open import Algebra.Bundles using (CommutativeMonoid)
open import Algebra.CostSaturation using (CostRelation)
open import Data.Rational.Base using (ℚ)

module Algebra.CostContinuationLower {c ℓ p}
  (M : CommutativeMonoid c ℓ)
  (R : CostRelation M p)
  (D : CommutativeMonoid.Carrier M)
  (L : ℚ)
  where

open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Rational.Base using (_+_; _*_; -_; ½; Positive; positive; _≤_; _<_; 0ℚ)
open import Data.Rational.Properties
  using (≤-refl; ≤-reflexive; ≤-<-trans; <-≤-trans; <-irrefl
        ; +-mono-<-≤; +-monoʳ-<; +-inverseʳ; +-identityʳ
        ; positive⁻¹; pos*pos⇒pos)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_) renaming (sym to ≡-sym; refl to ≡-refl)

open CommutativeMonoid M using (Carrier; ε)
open CostRelation R using (C)

-- An original cost of D strictly below L.
A : Set _
A = Σ ℚ (λ u → (u < L) × C D u)

open import Algebra.CostContinuationUp M R A using (H)

-- H x r for every rational r strictly below s produces an answer.
LB_H : Carrier → ℚ → Set _
LB_H x s = ∀ r → r < s → H x r → A

private
  -- Half the positive gap s + (− u). Two copies sum to s, so one copy stays strictly below s.
  half-gap : ∀ u s → u < s → 0ℚ < ½ * (s + - u)
  half-gap u s u<s = positive⁻¹ (½ * (s + - u)) {{pos*pos⇒pos ½ (s + - u) {{positive 0<d}}}}
    where 0<d : 0ℚ < s + - u
          0<d = ≤-<-trans (≤-reflexive (≡-sym (+-inverseʳ u))) (+-mono-<-≤ u<s (≤-refl { - u }))

  dbl : ∀ u s → (u + ½ * (s + - u)) + ½ * (s + - u) ≡ s
  dbl = solve-∀

  lt-step : ∀ u s → u < s → (u + ½ * (s + - u)) < s
  lt-step u s u<s =
    ≤-<-trans (≤-reflexive (≡-sym (+-identityʳ x))) (<-≤-trans (+-monoʳ-< x (half-gap u s u<s)) (≤-reflexive (dbl u s)))
    where x = u + ½ * (s + - u)

-- A continuation cost of D strictly below L returns an original cost still strictly below L.
below : ∀ r → r < L → H D r → A
below r r<L h = h δ {{positive (half-gap r L r<L)}} witness
  where
    δ : ℚ
    δ = ½ * (L + - r)
    witness : C D (r + δ) → A
    witness c = r + δ , lt-step r L r<L , c

-- A negative continuation cost of the unit is impossible once every original unit cost is at least 0.
unit-lb : (∀ u → C ε u → 0ℚ ≤ u) → ∀ r → r < 0ℚ → H ε r → A
unit-lb lb r r<0 h = h δ {{positive (half-gap r 0ℚ r<0)}} clash
  where
    δ : ℚ
    δ = ½ * (0ℚ + - r)
    clash : C ε (r + δ) → A
    clash c = ⊥-elim (<-irrefl ≡-refl le)
      where
        le : 0ℚ < 0ℚ
        le = ≤-<-trans (lb (r + δ) c) (lt-step r 0ℚ r<0)

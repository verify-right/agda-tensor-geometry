{-# OPTIONS --safe --without-K #-}
-- Coefficient of a finite sum of polynomials.
--
-- Used by the centre polynomial and the full node expansion.
--
-- The list representation is the one in Polynomial.ListRing, which needs
-- a commutative ring. Addition of lists is coefficientwise.
-- Lang, Algebra, GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.CoefficientSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin)
import Algebra.FinSum as FinSum
open import Matrix.Base semiring using (sum)
open import Polynomial.ListRing R using (Poly; coeff; coeff-+; polyRing)
open import Algebra.Properties.Semiring.Sum (CommutativeRing.semiring polyRing) using () renaming (sum to sumₚ)

-- Sum of a finite family, lowest degree first. The empty family is [].
psum : ∀ {n} → (Fin n → Poly) → Poly
psum = sumₚ

-- coeff (Σⱼ pⱼ) i = Σⱼ coeff pⱼ i, including n = 0.
coeff-sum : ∀ {n} (f : Fin n → Poly) i → coeff (psum f) i ≈ sum (λ j → coeff (f j) i)
coeff-sum f i = FinSum.hom +-monoid (λ p → coeff p i) (λ p q → coeff-+ p q i) refl f

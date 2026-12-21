{-# OPTIONS --safe --without-K #-}
-- Coefficient of a finite sum of polynomials.
--
-- SquareCentrePolynomial.coefficient extracts one degree from a sum of
-- monomials by the same recursion. That auxiliary statement, coeff-psum,
-- is private to the centre polynomial, so the identity is recorded here
-- for reuse. The empty sum is the zero polynomial.
--
-- The list representation is the one in Polynomial.ListRing, which needs
-- a commutative ring. Addition of lists is coefficientwise.
-- Lang, Algebra, GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.CoefficientSum {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero)
open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.List.Base using ([])
open import Data.Nat.Base using (zero; suc)
open import Function.Base using (_∘_)
open import Matrix.Base semiring using (sum)
open import Polynomial.ListRing R using (Poly; coeff; _+ₚ_; coeff-+)

-- Sum of a finite family, lowest degree first. The empty family is [].
psum : ∀ {n} → (Fin n → Poly) → Poly
psum {zero}  _ = []
psum {suc n} f = f fzero +ₚ psum (f ∘ fsuc)

-- coeff (Σⱼ pⱼ) i = Σⱼ coeff pⱼ i, including n = 0.
coeff-sum : ∀ {n} (f : Fin n → Poly) i → coeff (psum f) i ≈ sum (λ j → coeff (f j) i)
coeff-sum {zero}  _ _ = refl
coeff-sum {suc n} f i =
  trans (coeff-+ (f fzero) (psum (f ∘ fsuc)) i)
        (+-cong refl (coeff-sum (f ∘ fsuc) i))

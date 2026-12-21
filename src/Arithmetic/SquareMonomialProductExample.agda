{-# OPTIONS --safe --without-K #-}
-- (2ε) · (3ε²) = 6ε³. The coefficient of ε³ is 6, and the neighbouring
-- degrees are 0. A zero factor has coefficient 0 at the summed degree.
-- One trailing zero makes a longer list with the same coefficients.
module Arithmetic.SquareMonomialProductExample where

open import Data.Integer.Base using (+_; _*_)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Data.List.Base using ([] ; _∷_; _++_; length)
open import Data.Nat.Base using (zero; suc; _+_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Polynomial.ListRing +-*-commutativeRing
  using (Poly; coeff; _*ₚ_; _≈ₚ_; ≈-trans; coeffs)
open _≈ₚ_
open import Arithmetic.SquareCentrePolynomial +-*-commutativeRing using (monomial)
open import Arithmetic.SquareMonomialProduct +-*-commutativeRing using (monomial-product)

-- Coefficient of ε³, and the two neighbouring degrees.
degree : coeff (monomial (+ 2) 1 *ₚ monomial (+ 3) 2) (1 + 2) ≡ + 6
degree = refl

low : coeff (monomial (+ 2) 1 *ₚ monomial (+ 3) 2) 2 ≡ + 0
low = refl

high : coeff (monomial (+ 2) 1 *ₚ monomial (+ 3) 2) 4 ≡ + 0
high = refl

same : monomial (+ 2) 1 *ₚ monomial (+ 3) 2 ≈ₚ monomial ((+ 2) * (+ 3)) (1 + 2)
same = monomial-product (+ 2) (+ 3) 1 2

-- A zero coefficient on either factor.
zero-left : coeff (monomial (+ 0) 2 *ₚ monomial (+ 5) 1) (2 + 1) ≡ + 0
zero-left = refl

zero-right : coeff (monomial (+ 5) 2 *ₚ monomial (+ 0) 1) (2 + 1) ≡ + 0
zero-right = refl

zero-same : monomial (+ 0) 2 *ₚ monomial (+ 5) 1 ≈ₚ monomial ((+ 0) * (+ 5)) (2 + 1)
zero-same = monomial-product (+ 0) (+ 5) 2 1

-- Appending a trailing zero preserves coefficients and increases length.
trailing : ∀ (p : Poly) → (p ++ (+ 0 ∷ [])) ≈ₚ p
trailing [] = coeffs λ { zero → refl ; (suc _) → refl }
trailing (x ∷ p) = coeffs λ { zero → refl ; (suc n) → at (trailing p) n }

prod : Poly
prod = monomial (+ 2) 1 *ₚ monomial (+ 3) 2

longer : Poly
longer = prod ++ (+ 0 ∷ [])

lengths : length longer ≡ 5 × length (monomial ((+ 2) * (+ 3)) (1 + 2)) ≡ 4
lengths = refl , refl

longer-same : longer ≈ₚ monomial ((+ 2) * (+ 3)) (1 + 2)
longer-same = ≈-trans (trailing prod) same

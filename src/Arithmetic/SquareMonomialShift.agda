{-# OPTIONS --safe --without-K #-}
-- Coefficient shift by one monomial.
--
-- The product of the monomial w · ε^a with a polynomial p has coefficient
-- 0 at every degree t < a, and coefficient w · coeff p (t − a) at every
-- degree t ≥ a. The residual t − a is formed only under a ≤ t. At a = 0
-- the residual is t itself.
--
-- The two diagonal factors use the weight ω · ℓ^P and the degree recorded
-- by filter-power and diagonal-exponent. For a centre index of zero these
-- are the weight and ε-degree of SquareMonomials.monomial on that diagonal.
--
-- The list product needs a commutative ring.
-- Lang, Algebra, GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareMonomialShift {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
  using (Carrier; _≈_; _+_; _*_; 0#; refl; trans; +-cong; +-identityʳ)
open import Data.List.Base using ([] ; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤_; _∸_; s≤s)
open import Polynomial.ListRing R using (Poly; coeff; _*ₚ_; _≈ₚ_; coeff-*-cons; shift-*)
open import Arithmetic.SquareCentrePolynomial R using (monomial)

-- Degrees below a contribute nothing.
below : ∀ w a p t → t < a → coeff (monomial w a *ₚ p) t ≈ 0#
below w zero p t ()
below w (suc a) p zero lt =
  trans (_≈ₚ_.at (shift-* (monomial w a) p) zero) refl
below w (suc a) p (suc t) (s≤s lt) =
  trans (_≈ₚ_.at (shift-* (monomial w a) p) (suc t)) (below w a p t lt)

private
  pad : ∀ n → coeff (0# ∷ []) n ≈ 0#
  pad zero    = refl
  pad (suc _) = refl

-- At degree t ≥ a the coefficient is the weight times the residual coefficient.
carry : ∀ w a p t → a ≤ t → coeff (monomial w a *ₚ p) t ≈ w * coeff p (t ∸ a)
carry w zero p t le =
  trans (coeff-*-cons w [] p t)
        (trans (+-cong refl (pad t)) (+-identityʳ _))
carry w (suc a) p zero ()
carry w (suc a) p (suc t) (s≤s le) =
  trans (_≈ₚ_.at (shift-* (monomial w a) p) (suc t)) (carry w a p t le)

-- The two diagonal monomials, one for each pair of output labels.
module Diagonals
  (n h v₁ v₂ g k u₁ u₂ g′ : ℕ) (ω ω′ node : Carrier) (p : Poly) where

  open import Arithmetic.SquareFilterExponent using (diagonal-exponent; filter-power)
  open import Arithmetic.VandermondeInverse R using (pw)

  left-weight : Carrier
  left-weight = ω * pw node (filter-power n h v₁ v₂ g)

  left-degree : ℕ
  left-degree = diagonal-exponent n h v₁ v₂ g

  right-weight : Carrier
  right-weight = ω′ * pw node (filter-power n k u₁ u₂ g′)

  right-degree : ℕ
  right-degree = diagonal-exponent n k u₁ u₂ g′

  left-factor : Poly
  left-factor = monomial left-weight left-degree

  right-factor : Poly
  right-factor = monomial right-weight right-degree

  left-below : ∀ t → t < left-degree → coeff (left-factor *ₚ p) t ≈ 0#
  left-below = below left-weight left-degree p

  left-carry : ∀ t → left-degree ≤ t →
    coeff (left-factor *ₚ p) t ≈ left-weight * coeff p (t ∸ left-degree)
  left-carry = carry left-weight left-degree p

  right-below : ∀ t → t < right-degree → coeff (right-factor *ₚ p) t ≈ 0#
  right-below = below right-weight right-degree p

  right-carry : ∀ t → right-degree ≤ t →
    coeff (right-factor *ₚ p) t ≈ right-weight * coeff p (t ∸ right-degree)
  right-carry = carry right-weight right-degree p

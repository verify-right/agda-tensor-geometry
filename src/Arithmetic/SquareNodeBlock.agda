{-# OPTIONS --safe --without-K #-}
-- The paired vertex product times the centre polynomial.
--
-- Fix matching labels. The paired product at nodes i and j is the constant
-- C(h, k) times the four vertex polynomials A, A′, B and B′. The carrier is
-- a commutative ring, so these are elements of the list polynomial ring
-- R[ε]. Times Centre.centrePoly of the weight read on Fin q by toℕ, at the
-- node values, the product equals Expanded.at-nodes. The outer sum is
-- indexed by g. pw-^ matches each centre monomial with the monomial in
-- SquareTermProduct.summand, and summand≈term matches that summand with
-- Expanded.term.
--
-- This is the double sum, not the five-leg contraction.
--
-- Eto, Theorem 7.8.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
-- The polynomial ring is Lang, Algebra, GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareNodeBlock {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _*_; refl; *-cong)
open import Data.Fin.Base using (Fin; toℕ; combine)
open import Data.Fin.Properties using (toℕ≤pred[n])
open import Data.List.Base using (List; length)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Polynomial.ListRing R
  using (Poly; _*ₚ_; _≈ₚ_; coeffs; ≈-sym; ≈-trans; *-congʳ)
open import Polynomial.UnitNodeVanishing R using (Sep)
open import Arithmetic.VandermondeInverse R using (pw)
open import Arithmetic.SquareWeights R using (Weight; inverse)
open import Arithmetic.SquareCentreMap R using (restrict)
open import Arithmetic.SquareCentrePolynomial R using (monomial; module Centre)
open import Arithmetic.SquareNodePowers R using (pw-^)
open import Arithmetic.CoefficientSum R using (psum)
open import Arithmetic.SquarePolySum R using (psum-cong; psum-mul₂)
open import Arithmetic.SquareNodePolynomial R using (module Expanded)
import Arithmetic.SquareTermProduct R as Term

private
  open _≈ₚ_ using (at)

  -- Equal coefficients give equal monomials of one degree.
  monomial-≈ : ∀ a b d → a ≈ b → monomial a d ≈ₚ monomial b d
  monomial-≈ a b ℕ.zero eq = coeffs λ
    { ℕ.zero    → eq
    ; (ℕ.suc _) → refl }
  monomial-≈ a b (ℕ.suc d) eq = coeffs λ
    { ℕ.zero    → refl
    ; (ℕ.suc t) → at (monomial-≈ a b d eq) t }

-- The same parameters as SquareTermProduct.At.
module At (as : List Carrier) (sep : Sep as) (n : ℕ)
          (centre : Fin (length as)) (centre≡ : toℕ centre ≡ 2 ℕ.* n)
          (enough : 4 ℕ.* n ℕ.< length as) (w : Weight (ℕ × ℕ))
          (h v₁ v₂ k u₁ u₂ : Fin (ℕ.suc n)) where

  open Term.At as sep n centre centre≡ enough w h v₁ v₂ k u₁ u₂
    public using (q; L; node)
  open Term.At as sep n centre centre≡ enough w h v₁ v₂ k u₁ u₂
    using (C; A; A′; B; B′; centreMonomial; summand; summand≈term)
  open Expanded as sep n centre centre≡ enough w
    (toℕ h) (toℕ v₁) (toℕ v₂) (toℕ k) (toℕ u₁) (toℕ u₂)
    (toℕ≤pred[n] h) (toℕ≤pred[n] v₁) (toℕ≤pred[n] v₂)
    (toℕ≤pred[n] k) (toℕ≤pred[n] u₁) (toℕ≤pred[n] u₂)
    public using (at-nodes)

  -- C(h, k) · A · A′ · B · B′, with the centre factor still to be attached.
  paired : Fin L → Fin L → Poly
  paired i j =
    monomial C 0
    *ₚ A  (combine h v₁) (combine h i)
    *ₚ A′ (combine h v₂) (combine h i)
    *ₚ B  (combine k u₁) (combine k j)
    *ₚ B′ (combine k u₂) (combine k j)

  -- The paired product times the centre polynomial is the node sum.
  block : ∀ i j →
    paired i j *ₚ Centre.centrePoly (restrict {q} w) (node i) (node j) ≈ₚ
    at-nodes i j
  block i j = ≈-trans distributed (≈-trans to-summands to-terms)
    where
    open Centre (restrict {q} w) (node i) (node j) using (amplitude; deg)

    centreAt : Fin q → Fin q → Poly
    centreAt g g′ = monomial (amplitude g g′) (deg g g′)

    -- pw-^ replaces the Vandermonde powers by the semiring powers.
    monomial-bridge : ∀ g g′ → centreMonomial i j g g′ ≈ₚ centreAt g g′
    monomial-bridge g g′ =
      monomial-≈
        (inverse w (toℕ g , toℕ g′) * pw (node i) (toℕ g) * pw (node j) (toℕ g′))
        (amplitude g g′)
        (deg g g′)
        (*-cong (*-cong refl (pw-^ (node i) (toℕ g)))
                (pw-^ (node j) (toℕ g′)))

    -- One right factor. summand is paired times the Vandermonde monomial.
    summand-bridge : ∀ g g′ → summand i j g g′ ≈ₚ paired i j *ₚ centreAt g g′
    summand-bridge g g′ = *-congʳ (paired i j) (monomial-bridge g g′)

    distributed :
      paired i j *ₚ Centre.centrePoly (restrict {q} w) (node i) (node j) ≈ₚ
      psum (λ g → psum (λ g′ → paired i j *ₚ centreAt g g′))
    distributed = psum-mul₂ (paired i j) centreAt

    to-summands :
      psum (λ g → psum (λ g′ → paired i j *ₚ centreAt g g′)) ≈ₚ
      psum (λ g → psum (λ g′ → summand i j g g′))
    to-summands =
      psum-cong (λ g → psum-cong (λ g′ → ≈-sym (summand-bridge g g′)))

    to-terms :
      psum (λ g → psum (λ g′ → summand i j g g′)) ≈ₚ at-nodes i j
    to-terms =
      psum-cong (λ g → psum-cong (λ g′ → summand≈term i j g g′))

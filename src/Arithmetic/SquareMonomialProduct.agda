{-# OPTIONS --safe --without-K #-}
-- Product of two monomials.
--
-- The coefficient of M(a, r) · M(b, s) at degree t is a · b when t = r + s,
-- and zero otherwise. Thus M(a, r) · M(b, s) ≈ₚ M(a · b, r + s). Degrees
-- below r vanish. From r upward the coefficient is a times the residual
-- coefficient of M(b, s), which is b at degree s and zero elsewhere. Either
-- factor may be zero. The list built by multiplication need not be the list
-- built by monomial: lower degrees are sums with zero, and a trailing zero
-- changes the length. Equality is coefficientwise.
--
-- This is the monomial multiplication used by the expanded matched
-- polynomial, not the five-leg identity.
--
-- Eto, Theorem 7.8.
-- https://hexagonmath.org/pdf/2612.04265v1#page=33
-- Lang, Algebra, GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquareMonomialProduct {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R hiding (zero; _+_; +-assoc; +-comm)
open import Data.Nat.Base using (ℕ; _+_; _∸_; _<_; _≤_)
open import Data.Nat.Properties using
  ( <-≤-trans; <⇒≢; ≰⇒>; _≟_; _≤?_
  ; m≤m+n; m+n∸m≡n; m∸n+n≡m; +-comm )
open import Relation.Binary.PropositionalEquality as PE using (_≡_; _≢_)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.Reasoning.Setoid setoid
open import Polynomial.ListRing R using (coeff; _*ₚ_; _≈ₚ_; coeffs)
open import Arithmetic.SquareCentrePolynomial R using
  (monomial; monomial-hit; monomial-miss)
open import Arithmetic.SquareMonomialShift R using (below; carry)

-- M(a, r) · M(b, s) ≈ₚ M(a · b, r + s) at every degree.
monomial-product : ∀ (a b : Carrier) (r s : ℕ) →
  monomial a r *ₚ monomial b s ≈ₚ monomial (a * b) (r + s)
monomial-product a b r s = coeffs at
  where
  right = monomial (a * b) (r + s)

  not-below : ∀ {t} → t < r → t ≢ r + s
  not-below t<r = <⇒≢ (<-≤-trans t<r (m≤m+n r s))

  not-sum : ∀ {t} → t ∸ r ≢ s → t ≢ r + s
  not-sum ne eq = ne (PE.trans (PE.cong (_∸ r) eq) (m+n∸m≡n r s))

  -- t < r, so both coefficients are zero.
  under : ∀ t → t < r →
    coeff (monomial a r *ₚ monomial b s) t ≈ coeff right t
  under t t<r = begin
    coeff (monomial a r *ₚ monomial b s) t
      ≈⟨ below a r (monomial b s) t t<r ⟩
    0#
      ≈⟨ sym (monomial-miss (a * b) (r + s) t (not-below t<r)) ⟩
    coeff right t ∎

  -- The residual degree is s, so both coefficients are a · b.
  at-degree : ∀ t → r ≤ t → t ∸ r ≡ s →
    coeff (monomial a r *ₚ monomial b s) t ≈ coeff right t
  at-degree t r≤t eq = begin
    coeff (monomial a r *ₚ monomial b s) t
      ≈⟨ carry a r (monomial b s) t r≤t ⟩
    a * coeff (monomial b s) (t ∸ r)
      ≈⟨ *-cong refl (trans
           (reflexive (PE.cong (coeff (monomial b s)) eq))
           (monomial-hit b s)) ⟩
    a * b
      ≈⟨ sym (trans
           (reflexive (PE.cong (coeff right) summed))
           (monomial-hit (a * b) (r + s))) ⟩
    coeff right t ∎
    where
    summed : t ≡ r + s
    summed = PE.trans (PE.sym (m∸n+n≡m r≤t))
               (PE.trans (PE.cong (_+ r) eq) (+-comm s r))

  -- The residual degree misses s, so both coefficients are zero.
  off-degree : ∀ t → r ≤ t → t ∸ r ≢ s →
    coeff (monomial a r *ₚ monomial b s) t ≈ coeff right t
  off-degree t r≤t ne = begin
    coeff (monomial a r *ₚ monomial b s) t
      ≈⟨ carry a r (monomial b s) t r≤t ⟩
    a * coeff (monomial b s) (t ∸ r)
      ≈⟨ *-cong refl (monomial-miss b s (t ∸ r) ne) ⟩
    a * 0#
      ≈⟨ zeroʳ a ⟩
    0#
      ≈⟨ sym (monomial-miss (a * b) (r + s) t (not-sum ne)) ⟩
    coeff right t ∎

  residual : ∀ t → r ≤ t → Dec (t ∸ r ≡ s) →
    coeff (monomial a r *ₚ monomial b s) t ≈ coeff right t
  residual t r≤t (yes eq) = at-degree t r≤t eq
  residual t r≤t (no ne)  = off-degree t r≤t ne

  split : ∀ t → Dec (r ≤ t) →
    coeff (monomial a r *ₚ monomial b s) t ≈ coeff right t
  split t (no r≰t) = under t (≰⇒> r≰t)
  split t (yes r≤t) = residual t r≤t (t ∸ r ≟ s)

  at : ∀ t → coeff (monomial a r *ₚ monomial b s) t ≈ coeff right t
  at t = split t (r ≤? t)

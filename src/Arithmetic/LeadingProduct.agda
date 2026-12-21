{-# OPTIONS --safe --without-K #-}
-- Lowest degree of a product.
--
-- If the coefficients of p below a vanish and the coefficients of q below b
-- vanish, then the coefficients of p q below a + b vanish, and
--   coeff (p q) (a + b) = coeff p a · coeff q b.
-- Either leading coefficient may be zero, so the product may vanish. The
-- cases a = 0 and b = 0 are included: a bound of zero is vacuous.
--
-- The Cauchy formula writes coeff q (n ∸ i) for every i < n + 1. Each such i
-- satisfies i ≤ n, so the truncated difference is the exact residual. A
-- residual is passed to the vanishing hypothesis only under that inequality,
-- or under the corresponding inequality for the leading degree.
--
-- Polynomial.ListRing needs a commutative ring.
-- Lang, Algebra, GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.LeadingProduct {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
  using (Carrier; _≈_; _+_; _*_; 0#; refl; sym; trans; +-cong; *-cong
        ; zeroˡ; zeroʳ; +-identityʳ; reflexive)
open import Data.Nat.Base as ℕ using (ℕ; _<_; _≤_; _∸_; s≤s)
open import Data.Nat.Properties as NP
  using (≤-pred; ≤-trans; ≤-reflexive; +-monoˡ-≤; +-cancelˡ-≤; +-suc
        ; m+[n∸m]≡n; m+n∸m≡n; m≤m+n; ≰⇒>; _≤?_; <-cmp)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.Definitions using (Tri; tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; _≢_)
open import Polynomial.ListRing R using (Poly; coeff; _*ₚ_)
open import Polynomial.CauchyProduct R using (coeff-*)
open import Polynomial.BoundedSum R using (sumN-zero; sumN-single)
open import Arithmetic.SquareResidual R using (Below)

private
  -- a ≤ i ≤ t and t < a + b give t ∸ i < b.
  gap : ∀ a b t i → a ≤ i → i ≤ t → t < a ℕ.+ b → t ∸ i < b
  gap a b t i a≤i i≤t t< = +-cancelˡ-≤ a (ℕ.suc (t ∸ i)) b packed
    where
    step₁ : a ℕ.+ (t ∸ i) ≤ i ℕ.+ (t ∸ i)
    step₁ = +-monoˡ-≤ (t ∸ i) a≤i
    step₂ : a ℕ.+ (t ∸ i) ≤ t
    step₂ = ≤-trans step₁ (≤-reflexive (m+[n∸m]≡n i≤t))
    step₃ : ℕ.suc (a ℕ.+ (t ∸ i)) ≤ a ℕ.+ b
    step₃ = ≤-trans (s≤s step₂) t<
    packed : a ℕ.+ ℕ.suc (t ∸ i) ≤ a ℕ.+ b
    packed = ≤-trans (≤-reflexive (+-suc a (t ∸ i))) step₃

  -- a < d ≤ a + b gives (a + b) ∸ d < b.
  high-gap : ∀ a b d → a < d → d ≤ a ℕ.+ b → (a ℕ.+ b) ∸ d < b
  high-gap a b d a<d d≤ = +-cancelˡ-≤ a (ℕ.suc r) b packed
    where
    r = (a ℕ.+ b) ∸ d
    step : ℕ.suc a ℕ.+ r ≤ a ℕ.+ b
    step = ≤-trans (+-monoˡ-≤ r a<d) (≤-reflexive (m+[n∸m]≡n d≤))
    packed : a ℕ.+ ℕ.suc r ≤ a ℕ.+ b
    packed = ≤-trans (≤-reflexive (+-suc a r)) step

-- Coefficients of p q below a + b vanish.
below : ∀ p q a b → Below a p → Below b q → Below (a ℕ.+ b) (p *ₚ q)
below p q a b pb qb t t< =
  trans (coeff-* p q t)
        (sumN-zero (ℕ.suc t) (λ i → coeff p i * coeff q (t ∸ i)) term)
  where
  term : ∀ i → i < ℕ.suc t → coeff p i * coeff q (t ∸ i) ≈ 0#
  term i i< = decide (a ≤? i)
    where
    decide : Dec (a ≤ i) → coeff p i * coeff q (t ∸ i) ≈ 0#
    decide (yes a≤i) =
      trans (*-cong refl (qb (t ∸ i) (gap a b t i a≤i (≤-pred i<) t<))) (zeroʳ _)
    decide (no ¬a≤i) =
      trans (*-cong (pb i (≰⇒> ¬a≤i)) refl) (zeroˡ _)

-- The first coefficient that the two bounds permit.
leading : ∀ p q a b → Below a p → Below b q →
  coeff (p *ₚ q) (a ℕ.+ b) ≈ coeff p a * coeff q b
leading p q a b pb qb =
  trans (coeff-* p q (a ℕ.+ b))
  (trans (sumN-single (ℕ.suc (a ℕ.+ b))
            (λ i → coeff p i * coeff q ((a ℕ.+ b) ∸ i))
            a (s≤s (m≤m+n a b)) off)
         (*-cong refl (reflexive (PE.cong (coeff q) (m+n∸m≡n a b)))))
  where
  off : ∀ d → d < ℕ.suc (a ℕ.+ b) → d ≢ a →
    coeff p d * coeff q ((a ℕ.+ b) ∸ d) ≈ 0#
  off d d< ne = classify (<-cmp d a)
    where
    classify : Tri (d < a) (d ≡ a) (a < d) →
      coeff p d * coeff q ((a ℕ.+ b) ∸ d) ≈ 0#
    classify (tri< lt _ _) = trans (*-cong (pb d lt) refl) (zeroˡ _)
    classify (tri≈ _ eq _) = ⊥-elim (ne eq)
    classify (tri> _ _ gt) =
      trans (*-cong refl (qb ((a ℕ.+ b) ∸ d) (high-gap a b d gt (≤-pred d<))))
            (zeroʳ _)

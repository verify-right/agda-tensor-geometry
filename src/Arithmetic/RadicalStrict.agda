{-# OPTIONS --safe --without-K #-}
-- Equality in Minkowski's inequality for the ℚ[√d] lengths places a point on the segment.
-- If |z - p| + |q - z| <= |q - p| then z - p and q - z are parallel and point the same way
-- (`strict-minkowski`, `strict-minkowski-dot`), so z lies on [p, q] (`collinear-seg`).
open import Data.Rational.Base using (ℚ; 0ℚ; _*_; _<_)
open import Data.Product.Base using (_×_)
open import Relation.Binary.PropositionalEquality using (_≡_)
module Arithmetic.RadicalStrict (d : ℚ) (0<d : 0ℚ < d)
  (irr : ∀ a b → a * a ≡ d * (b * b) → a ≡ 0ℚ × b ≡ 0ℚ) where

open import Arithmetic.ConvexSplit using (Point; add; diff)
open import Arithmetic.EuclidLength using (norm²; dot)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.ProjectionChain using (cross)
open import Arithmetic.RadicalLength using (module Over)
open import Arithmetic.Segment using (Seg)
open import Arithmetic.SegmentCollinear using (collinear-seg)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (_+_; _-_; -_)
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (refl; sym; trans; subst; cong₂)
open Over d 0<d irr
open OrderedAbelianGroup radicalGroup using () renaming (_+_ to _⊕_; _≤_ to _≤R_; ≤-antisym to ≤R-antisym)
open import Arithmetic.LengthLaws using (LengthLaws)
open LengthLaws radicalLengths using (len-triangle)

private
  add-diff : ∀ p z q → add (diff z p) (diff q z) ≡ diff q p
  add-diff (p₁ , p₂) (z₁ , z₂) (q₁ , q₂) = cong₂ _,_ (e p₁ z₁ q₁) (e p₂ z₂ q₂)
    where
    e : ∀ p z q → (z - p) + (q - z) ≡ q - p
    e = solve-∀

  cross-form : ∀ x₁ y₁ x₂ y₂ → x₁ * y₂ + - (x₂ * y₁) ≡ 0ℚ → cross (x₁ , y₁) (x₂ , y₂) ≡ 0ℚ
  cross-form x₁ y₁ x₂ y₂ h = trans (sym (ring x₁ y₁ x₂ y₂)) h
    where
    ring : ∀ x₁ y₁ x₂ y₂ → x₁ * y₂ + - (x₂ * y₁) ≡ x₁ * y₂ - y₁ * x₂
    ring = solve-∀

  strict-at : ∀ p z q {a b c} → IsLenR (diff z p) a → IsLenR (diff q z) b → IsLenR (diff q p) c →
    a ⊕ b ≤R c → Seg p q z
  strict-at (p₁ , p₂) (z₁ , z₂) (q₁ , q₂) {a} {b} {c} A B C h =
    collinear-seg (p₁ , p₂) (z₁ , z₂) (q₁ , q₂)
      (cross-form (z₁ - p₁) (z₂ - p₂) (q₁ - z₁) (q₂ - z₂) (strict-minkowski A B C' c≡))
      (strict-minkowski-dot A B C' c≡)
    where
    C' : IsLenR (add (z₁ - p₁ , z₂ - p₂) (q₁ - z₁ , q₂ - z₂)) c
    C' = subst (λ u → IsLenR u c) (sym (add-diff (p₁ , p₂) (z₁ , z₂) (q₁ , q₂))) C
    c≡ : c ≡ a ⊕ b
    c≡ = ≤R-antisym {c} {a ⊕ b} (len-triangle A B C') h

-- Strict convexity of the ℚ[√d] length, in the form `StrictSegments.strict` takes.
radicalStrict : ∀ {p z q a b c} → IsLenR (diff z p) a → IsLenR (diff q z) b → IsLenR (diff q p) c →
  a ⊕ b ≤R c → Seg p q z
radicalStrict {p} {z} {q} = strict-at p z q

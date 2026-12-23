{-# OPTIONS --safe --without-K #-}
-- Orientation of rational point triples.
--
--   orient p q r = cross (q - p) (r - p)
--
-- is twice the signed area of the triangle p q r. It is positive when
-- p, q, r turn counterclockwise, negative when they turn clockwise, and zero
-- exactly when the points are collinear (including coincident points).
-- Every identity is a polynomial identity and is proved by the ring solver;
-- the sign trichotomy is `Q.<-cmp`.
--
-- Reference: Brun, Dufourd, Magaud, "Designing and proving correct a convex
-- hull algorithm with hypermaps in Coq", Computational Geometry 43 (2010),
-- Def. 4 (orientation predicate); here the degenerate (collinear) case is
-- kept as a third outcome.
module Arithmetic.Orientation where

open import Arithmetic.ConvexSplit using (Point; diff; add; scale)
open import Arithmetic.ProjectionChain using (cross)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _-_; _*_; -_; _<_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)

orient : Point → Point → Point → ℚ
orient p q r = cross (diff q p) (diff r p)

-- Cyclic symmetry.
orient-cyclic : ∀ p q r → orient p q r ≡ orient q r p
orient-cyclic (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) = go p₁ p₂ q₁ q₂ r₁ r₂
  where
  go : ∀ p₁ p₂ q₁ q₂ r₁ r₂ →
    (((q₁) - (p₁)) * ((r₂) - (p₂)) - ((q₂) - (p₂)) * ((r₁) - (p₁))) ≡ (((r₁) - (q₁)) * ((p₂) - (q₂)) - ((r₂) - (q₂)) * ((p₁) - (q₁)))
  go = solve-∀

-- Transposing two points negates the orientation.
orient-swap : ∀ p q r → orient q p r ≡ - orient p q r
orient-swap (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) = go p₁ p₂ q₁ q₂ r₁ r₂
  where
  go : ∀ p₁ p₂ q₁ q₂ r₁ r₂ →
    (((p₁) - (q₁)) * ((r₂) - (q₂)) - ((p₂) - (q₂)) * ((r₁) - (q₁))) ≡ - (((q₁) - (p₁)) * ((r₂) - (p₂)) - ((q₂) - (p₂)) * ((r₁) - (p₁)))
  go = solve-∀

orient-swap′ : ∀ p q r → orient p r q ≡ - orient p q r
orient-swap′ (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) = go p₁ p₂ q₁ q₂ r₁ r₂
  where
  go : ∀ p₁ p₂ q₁ q₂ r₁ r₂ →
    (((r₁) - (p₁)) * ((q₂) - (p₂)) - ((r₂) - (p₂)) * ((q₁) - (p₁))) ≡ - (((q₁) - (p₁)) * ((r₂) - (p₂)) - ((q₂) - (p₂)) * ((r₁) - (p₁)))
  go = solve-∀

-- Repeated points are collinear.
orient-same₁ : ∀ p r → orient p p r ≡ 0ℚ
orient-same₁ (p₁ , p₂) (r₁ , r₂) = go p₁ p₂ r₁ r₂
  where
  go : ∀ p₁ p₂ r₁ r₂ →
    (((p₁) - (p₁)) * ((r₂) - (p₂)) - ((p₂) - (p₂)) * ((r₁) - (p₁))) ≡ 0ℚ
  go = solve-∀

orient-same₂ : ∀ p q → orient p q p ≡ 0ℚ
orient-same₂ (p₁ , p₂) (q₁ , q₂) = go p₁ p₂ q₁ q₂
  where
  go : ∀ p₁ p₂ q₁ q₂ →
    (((q₁) - (p₁)) * ((p₂) - (p₂)) - ((q₂) - (p₂)) * ((p₁) - (p₁))) ≡ 0ℚ
  go = solve-∀

orient-same₃ : ∀ p q → orient p q q ≡ 0ℚ
orient-same₃ (p₁ , p₂) (q₁ , q₂) = go p₁ p₂ q₁ q₂
  where
  go : ∀ p₁ p₂ q₁ q₂ →
    (((q₁) - (p₁)) * ((q₂) - (p₂)) - ((q₂) - (p₂)) * ((q₁) - (p₁))) ≡ 0ℚ
  go = solve-∀

-- Translation invariance.
orient-translate : ∀ t p q r → orient (add t p) (add t q) (add t r) ≡ orient p q r
orient-translate (t₁ , t₂) (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) = go t₁ t₂ p₁ p₂ q₁ q₂ r₁ r₂
  where
  go : ∀ t₁ t₂ p₁ p₂ q₁ q₂ r₁ r₂ →
    (((((t₁) + (q₁))) - (((t₁) + (p₁)))) * ((((t₂) + (r₂))) - (((t₂) + (p₂)))) - ((((t₂) + (q₂))) - (((t₂) + (p₂)))) * ((((t₁) + (r₁))) - (((t₁) + (p₁))))) ≡ (((q₁) - (p₁)) * ((r₂) - (p₂)) - ((q₂) - (p₂)) * ((r₁) - (p₁)))
  go = solve-∀

-- Scaling by k multiplies the orientation by k².
orient-scale : ∀ k p q r → orient (scale k p) (scale k q) (scale k r) ≡ (k * k) * orient p q r
orient-scale k (p₁ , p₂) (q₁ , q₂) (r₁ , r₂) = go k p₁ p₂ q₁ q₂ r₁ r₂
  where
  go : ∀ k p₁ p₂ q₁ q₂ r₁ r₂ →
    ((((k * (q₁))) - ((k * (p₁)))) * (((k * (r₂))) - ((k * (p₂)))) - (((k * (q₂))) - ((k * (p₂)))) * (((k * (r₁))) - ((k * (p₁))))) ≡ (k * k) * (((q₁) - (p₁)) * ((r₂) - (p₂)) - ((q₂) - (p₂)) * ((r₁) - (p₁)))
  go = solve-∀

-- Trichotomy: three cases, the third one being collinearity.
data Orientation (p q r : Point) : Set where
  ccw       : 0ℚ < orient p q r → Orientation p q r
  collinear : orient p q r ≡ 0ℚ → Orientation p q r
  cw        : orient p q r < 0ℚ → Orientation p q r

orientation : ∀ p q r → Orientation p q r
orientation p q r with Q.<-cmp 0ℚ (orient p q r)
... | tri< lt _ _ = ccw lt
... | tri≈ _ eq _ = collinear (sym eq)
... | tri> _ _ gt = cw gt

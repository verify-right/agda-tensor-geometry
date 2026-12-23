{-# OPTIONS --safe --without-K #-}
-- The triangle (0,0), (1,0), (0,1): its polygon, its ℓ¹ width and its
-- Euclidean perimeter in ℚ[√2].
module Arithmetic.HullPolygonExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.HullPolygon
open import Arithmetic.Halving using (ℚ-distrib)
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.PolygonPerimeter using (Per)
open import Arithmetic.PolygonWidth using (width)
open import Arithmetic.PolygonWidthExample using (L1Lengths)
open import Arithmetic.ProjectionChain using (Vec; Polygon; up; lo; edges)
open import Arithmetic.RadicalIndepExample using (sqrt2-irrational)
open import Arithmetic.RadicalLength
open import Arithmetic.RadicalOrder
open import Arithmetic.RadicalTower using (ℕ→ℚ)
open import Arithmetic.Squarefree using (sf)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_,_; _×_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; ∣_∣; _<_; _≤_; NonNegative)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  o : Point
  o = 0ℚ , 0ℚ
  x₁ y₁ : Point
  x₁ = 1ℚ , 0ℚ
  y₁ = 0ℚ , 1ℚ

triangle : HullRep (o ∷ x₁ ∷ y₁ ∷ [])
triangle = hullPolygon o (x₁ ∷ y₁ ∷ [])

-- The walk starts at the lowest, leftmost point, goes right along the base,
-- up the hypotenuse, and back down the left side.
base-triangle : HullRep.base triangle ≡ o
base-triangle = refl

up-triangle : up (HullRep.poly triangle) ≡ (1ℚ , 0ℚ) ∷ (- 1ℚ , 1ℚ) ∷ []
up-triangle = refl

lo-triangle : lo (HullRep.poly triangle) ≡ (0ℚ , - 1ℚ) ∷ []
lo-triangle = refl

-- Width for the ℓ¹ length |x| + |y|: ½ (1 + 2 + 1) = 2.
private
  n1 : ℚ × ℚ → ℚ
  n1 (x , y) = ∣ x ∣ + ∣ y ∣

width-ℓ¹ : width ℚ-group L1Lengths ℚ-scaling ℚ-distrib n1 (λ e → refl) (HullRep.poly triangle) ≡ 1ℚ + 1ℚ
width-ℓ¹ = refl

-- Euclidean perimeter in ℚ[√2]: ‖(1,0)‖ + ‖(−1,1)‖ + ‖(0,−1)‖ = 1 + √2 + 1.
private
  two : ℚ
  two = ℕ→ℚ (sf 2 (λ ()))
  0<two : 0ℚ < two
  0<two = Q.positive⁻¹ two {{_}}

open Order two 0<two sqrt2-irrational
open Over two 0<two sqrt2-irrational

private
  ge0 : ∀ {p} → .{{_ : NonNegative p}} → 0ℚ ≤ p
  ge0 {p} = Q.nonNegative⁻¹ p

perimeter-√2 : Per radicalGroup radicalLengths (edges (HullRep.poly triangle)) ((1ℚ , 0ℚ) ⊕ ((0ℚ , 1ℚ) ⊕ ((1ℚ , 0ℚ) ⊕ zeroR)))
perimeter-√2 = Per.cons base (Per.cons hypotenuse (Per.cons side Per.nil))
  where
  open import Data.Sum.Base using (inj₁; inj₂)
  base : IsLenR (1ℚ , 0ℚ) (1ℚ , 0ℚ)
  base = mkLen (inj₁ (ge0 , ge0)) refl
  hypotenuse : IsLenR (- 1ℚ , 1ℚ) (0ℚ , 1ℚ)
  hypotenuse = mkLen (inj₂ (ge0 , ge0)) refl
  side : IsLenR (0ℚ , - 1ℚ) (1ℚ , 0ℚ)
  side = mkLen (inj₁ (ge0 , ge0)) refl

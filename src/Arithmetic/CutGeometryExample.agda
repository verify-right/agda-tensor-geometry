{-# OPTIONS --safe --without-K #-}
-- Executable examples for Arithmetic.CutGeometry.
module Arithmetic.CutGeometryExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Arithmetic.CutGeometry
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- π (x, y) = x and f (x, y) = y: the cut line is the x-axis.
π f : AffineForm
π = affine 1ℚ 0ℚ 0ℚ
f = affine 0ℚ 1ℚ 0ℚ

-- H is the convex hull of the two points (1, 1) and (1, -1).
P Q' : Point
P  = 1ℚ , 1ℚ
Q' = 1ℚ , - 1ℚ

V : Point → Set
V x = x ≡ P ⊎ x ≡ Q'

H : Point → Set
H = Hull V

-- The two points have the same π-value and lie strictly in opposite halves.
cross = crossing π f {H = H} hull-convex {p = P} {q = Q'} (gen (inj₁ refl)) (gen (inj₂ refl))
          (Q.<⇒≤ (Q.positive⁻¹ 1ℚ)) (Q.<⇒≤ (Q.negative⁻¹ (- 1ℚ))) refl

-- The crossing point is (1, 0).
cross-point : proj₁ cross ≡ (1ℚ , 0ℚ)
cross-point = refl

-- A segment contained in the line: R and S both have f = 0 and the same
-- projection ρ (x, y) = y, so R is the crossing.
ρ : AffineForm
ρ = affine 0ℚ 1ℚ 0ℚ

R S : Point
R = 0ℚ , 0ℚ
S = 1ℚ , 0ℚ

on-line-cross =
  crossing ρ f {H = Hull (λ x → x ≡ R ⊎ x ≡ S)} hull-convex {p = R} {q = S}
    (gen (inj₁ refl)) (gen (inj₂ refl)) Q.≤-refl Q.≤-refl refl

on-line-point : proj₁ on-line-cross ≡ R
on-line-point = refl

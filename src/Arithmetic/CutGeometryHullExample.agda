{-# OPTIONS --safe --without-K #-}
-- Executable example for Arithmetic.CutGeometryHull and
-- Arithmetic.CutGeometryWidth.
--
-- H is the convex hull of the square with corners (0,0), (2,0), (0,2),
-- (2,2). The projection is π(x,y) = x and the cut line is y = 1. Both
-- pieces project onto [0, 2], so the seam does too and
--   (2 − 0) + (2 − 0) = (hull length 2) + (seam length 2).
module Arithmetic.CutGeometryHullExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryHull
open import Arithmetic.CutGeometryWidth using (Endpoints; item; seam-out)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.ProjectionCutSum using (CutItem; module CutItem)
open import Data.Integer.Base using (ℤ; +_; +≤+; -≤+)
open import Data.Nat.Base using (z≤n; s≤s)
open import Data.Rational.Base using (*≤*; ℚ; 0ℚ; 1ℚ; -_; _≤_; _+_)
import Data.Rational.Properties as Q
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

π f : AffineForm
π = affine 1ℚ 0ℚ 0ℚ
f = affine 0ℚ 1ℚ (- 1ℚ)

c₀₀ c₂₀ c₀₂ c₂₂ : Point
c₀₀ = 0ℚ , 0ℚ
c₂₀ = ι (+ 2) , 0ℚ
c₀₂ = 0ℚ , ι (+ 2)
c₂₂ = ι (+ 2) , ι (+ 2)

V : Point → Set
V x = (x ≡ c₀₀ ⊎ x ≡ c₂₀) ⊎ (x ≡ c₀₂ ⊎ x ≡ c₂₂)

H : Point → Set
H = Hull V

zero≤zero : ι (+ 0) ≤ ι (+ 0)
zero≤zero = Q.≤-refl

zero≤two : ι (+ 0) ≤ ι (+ 2)
zero≤two = *≤* (+≤+ z≤n)

two≤two : ι (+ 2) ≤ ι (+ 2)
two≤two = Q.≤-refl

-- π ∈ [0, 2] on the generators, hence on H.
strip : ∀ {x} → H x → ι (+ 0) ≤ AffineForm.eval π x × AffineForm.eval π x ≤ ι (+ 2)
strip = hull-bounds π (hull-convex {V}) gens
  where
  gens : ∀ {v} → V v → ι (+ 0) ≤ AffineForm.eval π v × AffineForm.eval π v ≤ ι (+ 2)
  gens (inj₁ (inj₁ refl)) = zero≤zero , zero≤two
  gens (inj₁ (inj₂ refl)) = zero≤two , two≤two
  gens (inj₂ (inj₁ refl)) = zero≤zero , zero≤two
  gens (inj₂ (inj₂ refl)) = zero≤two , two≤two


-- Corners c₀₂, c₂₂ lie in the upper piece (f = 1) and c₀₀, c₂₀ in the
-- lower piece (f = −1); their π-values are the ends 0 and 2.
extremes : Extremes π f (hull-convex {V}) (+ 0) (+ 2) (+ 0) (+ 2)
extremes = record
  { upper-bound = λ { (Hx , _) → strip Hx }
  ; lower-bound = λ { (Hx , _) → strip Hx }
  ; upper-min = c₀₂ , (gen (inj₂ (inj₁ refl)) , *≤* (+≤+ z≤n)) , refl
  ; upper-max = c₂₂ , (gen (inj₂ (inj₂ refl)) , *≤* (+≤+ z≤n)) , refl
  ; lower-min = c₀₀ , (gen (inj₁ (inj₁ refl)) , *≤* -≤+) , refl
  ; lower-max = c₂₀ , (gen (inj₁ (inj₂ refl)) , *≤* -≤+) , refl
  }

E : Endpoints π f (hull-convex {V}) (+ 0) (+ 2) (+ 0) (+ 2)
E = endpoints π f (hull-convex {V}) (+ 0) (+ 2) (+ 0) (+ 2) extremes

-- The seam has the value 1 (the point (1, 1)), by the intermediate value
-- step on each piece.
seam-value : Values π (Seam f H) (ι (+ 1))
seam-value = seam-out π f (hull-convex {V}) (+ 0) (+ 2) (+ 0) (+ 2) E
  ((*≤* (+≤+ z≤n) , *≤* (+≤+ (s≤s z≤n)) ) , (*≤* (+≤+ z≤n) , *≤* (+≤+ (s≤s z≤n))))

-- The weighted cut item: piece lengths 2 and 2, hull length 2, seam length 2.
cutItem₁ : CutItem
cutItem₁ = item π f (hull-convex {V}) (+ 0) (+ 2) (+ 0) (+ 2) E seam-value (+ 1)

pieces-computed : CutItem.piece⁺ cutItem₁ ≡ + 2 × CutItem.piece⁻ cutItem₁ ≡ + 2
pieces-computed = refl , refl

hull-seam-computed : CutItem.hull cutItem₁ ≡ + 2 × CutItem.seam cutItem₁ ≡ + 2
hull-seam-computed = refl , refl

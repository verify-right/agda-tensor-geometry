{-# OPTIONS --safe --without-K #-}
-- Endpoint witnesses from Arithmetic.CutGeometry to the width identity.
--
-- Suppose the π-values of the two closed pieces of a convex set H are the
-- closed intervals [a, b] and [c, d] with integer endpoints (embedded in ℚ
-- by Arithmetic.IntegerRational.ι) and the seam has a value t₀. Then
--   * the seam values are exactly the values in both intervals, so the
--     seam projects onto [max(a,c), min(b,d)], and
--   * a ≤ b, c ≤ d and max(a,c) ≤ min(b,d),
-- which are the hypotheses of Arithmetic.ProjectionCut.Interval and
-- Arithmetic.ProjectionCutSum.fromInterval. The resulting CutItem carries
-- (b−a) + (d−c) ≡ (hull length) + (seam length).
--
-- The interval hypotheses are arguments. For a finite hull they come from
-- Arithmetic.ProjectionHull (containment) and an intermediate-value step
-- on the pieces; neither is derived here. A sampled width need not agree
-- with the Euclidean width of the hull, and no such agreement is claimed.
module Arithmetic.CutGeometryWidth where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm)
open import Arithmetic.CutGeometry
open import Arithmetic.IntegerRational using (ι; reflect-≤)
open import Arithmetic.ProjectionCutSum using (CutItem; fromInterval)
import Data.Integer.Base as ℤ
open import Data.Integer.Base using (ℤ; _⊔_; _⊓_; _≤_)
open import Data.Integer.Properties using (⊔-lub; ⊓-glb)
import Data.Rational.Base as ℚ
import Data.Rational.Properties as Q
open import Data.Product.Base using (_×_; _,_; ∃)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; trans)

module _ (π f : AffineForm) {H : Point → Set} (conv : Convex H)
         (a b c d : ℤ) where
  private
    eπ = AffineForm.eval π

  -- Upper piece projects onto [a, b], lower piece onto [c, d].
  record Endpoints : Set where
    field
      upper-in  : ∀ {t} → Values π (Upper f H) t → ι a ℚ.≤ t × t ℚ.≤ ι b
      lower-in  : ∀ {t} → Values π (Lower f H) t → ι c ℚ.≤ t × t ℚ.≤ ι d
      upper-out : ∀ {t} → ι a ℚ.≤ t → t ℚ.≤ ι b → Values π (Upper f H) t
      lower-out : ∀ {t} → ι c ℚ.≤ t → t ℚ.≤ ι d → Values π (Lower f H) t

  -- A seam value lies in both intervals; conversely a value in both
  -- intervals is a seam value (Arithmetic.CutGeometry.seam-overlap).
  seam-in : Endpoints → ∀ {t} → Values π (Seam f H) t →
    (ι a ℚ.≤ t × t ℚ.≤ ι b) × (ι c ℚ.≤ t × t ℚ.≤ ι d)
  seam-in E s = upper-in (seam-upper π f conv s) , lower-in (seam-lower π f conv s)
    where open Endpoints E

  seam-out : Endpoints → ∀ {t} →
    (ι a ℚ.≤ t × t ℚ.≤ ι b) × (ι c ℚ.≤ t × t ℚ.≤ ι d) → Values π (Seam f H) t
  seam-out E ((a≤t , t≤b) , (c≤t , t≤d)) =
    seam-overlap π f conv (upper-out a≤t t≤b) (lower-out c≤t t≤d)
    where open Endpoints E

  -- Order of the endpoints, from one seam value.
  orders : Endpoints → ∀ {t} → Values π (Seam f H) t →
    (a ≤ b) × (c ≤ d) × ((a ⊔ c) ≤ (b ⊓ d))
  orders E s with seam-in E s
  ... | (a≤t , t≤b) , (c≤t , t≤d) =
    a≤b , c≤d , ⊔-lub (⊓-glb a≤b a≤d) (⊓-glb c≤b c≤d)
    where
    a≤b = reflect-≤ (Q.≤-trans a≤t t≤b)
    c≤d = reflect-≤ (Q.≤-trans c≤t t≤d)
    a≤d = reflect-≤ (Q.≤-trans a≤t t≤d)
    c≤b = reflect-≤ (Q.≤-trans c≤t t≤b)

  -- The weighted width item of Arithmetic.ProjectionCutSum for the cut.
  item : Endpoints → ∀ {t} → Values π (Seam f H) t → (w : ℤ) → CutItem
  item E s w with orders E s
  ... | a≤b , c≤d , meets = fromInterval w a b c d a≤b c≤d meets

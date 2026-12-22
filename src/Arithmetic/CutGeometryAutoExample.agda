{-# OPTIONS --safe --without-K #-}
-- Executable examples for Arithmetic.CutGeometryAuto: the extremes of a
-- projection on the two pieces of a hull are computed from the vertex
-- list, with no hand-built certificate.
--
-- Triangle (0,0), (4,0), (0,2), cut by y = 1, projected to x:
--   upper piece [0, 2], lower piece [0, 4]
--   (as in Arithmetic.CutGeometryDualExample, where the certificate is by hand).
-- Pentagon (0,0), (4,0), (5,3), (2,5), (-1,2), cut by 2y − 3 = 0, projected
-- to x: the crossings have x = 5/2, 9/2, 3/5, 17/5, −3/4, 1/4, so
--   upper piece [−1, 5], lower piece [−3/4, 9/2]  (non-integral endpoint).
-- Cut with y = 10: both pieces handled as empty/nonempty explicitly.
module Arithmetic.CutGeometryAutoExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm; affine)
open import Arithmetic.CutGeometry
open import Arithmetic.CutGeometryAuto
open import Arithmetic.IntegerRational using (ι)
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_; _/_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

-- The endpoints of a piece, if it is nonempty.
endpoints : ∀ π P → Piece π P → Maybe (ℚ × ℚ)
endpoints _ _ (inj₁ _) = nothing
endpoints _ _ (inj₂ (a , b , _)) = just (a , b)

upper-ends lower-ends : AffineForm → AffineForm → List Point → Maybe (ℚ × ℚ)
upper-ends π f V = endpoints π (Upper f (Hull (_∈ V))) (upper-piece π f V)
lower-ends π f V = endpoints π (Lower f (Hull (_∈ V))) (lower-piece π f V)

π : AffineForm
π = affine 1ℚ 0ℚ 0ℚ

pt : ℤ → ℤ → Point
pt x y = ι x , ι y

-- Triangle, f = y − 1.
triangle : List Point
triangle = pt (+ 0) (+ 0) ∷ pt (+ 4) (+ 0) ∷ pt (+ 0) (+ 2) ∷ []

f₁ : AffineForm
f₁ = affine 0ℚ 1ℚ (- 1ℚ)

triangle-upper : upper-ends π f₁ triangle ≡ just (ι (+ 0) , ι (+ 2))
triangle-upper = refl

triangle-lower : lower-ends π f₁ triangle ≡ just (ι (+ 0) , ι (+ 4))
triangle-lower = refl

-- Pentagon, f = 2y − 3.
pentagon : List Point
pentagon = pt (+ 0) (+ 0) ∷ pt (+ 4) (+ 0) ∷ pt (+ 5) (+ 3) ∷ pt (+ 2) (+ 5) ∷ pt -[1+ 0 ] (+ 2) ∷ []

f₂ : AffineForm
f₂ = affine 0ℚ (ι (+ 2)) (ι -[1+ 2 ])

pentagon-upper : upper-ends π f₂ pentagon ≡ just (ι -[1+ 0 ] , ι (+ 5))
pentagon-upper = refl

pentagon-lower : lower-ends π f₂ pentagon ≡ just (-[1+ 2 ] / 4 , (+ 9) / 2)
pentagon-lower = refl

-- Cut above the pentagon, f = y − 10: the upper piece is empty.
f₃ : AffineForm
f₃ = affine 0ℚ 1ℚ (ι -[1+ 9 ])

pentagon-empty : upper-ends π f₃ pentagon ≡ nothing
pentagon-empty = refl

pentagon-all-lower : lower-ends π f₃ pentagon ≡ just (ι -[1+ 0 ] , ι (+ 5))
pentagon-all-lower = refl

-- The empty list has two empty pieces.
no-points : upper-ends π f₁ [] ≡ nothing
no-points = refl

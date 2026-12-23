{-# OPTIONS --safe --without-K #-}
-- Computed checks for Arithmetic.EarClip.
module Arithmetic.EarClipExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EarClip
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.List.Base using (List; _∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; _/_)
open import Relation.Nullary.Decidable using (yes; no; Dec; True; False; toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

private
  pt : ℤ → ℤ → Point
  pt x y = x / 1 , y / 1

-- A convex pentagon in counterclockwise order.
pentagon : List Point
pentagon = pt (+ 0) (+ 0) ∷ pt (+ 4) (+ 0) ∷ pt (+ 5) (+ 3) ∷ pt (+ 2) (+ 5) ∷ pt -[1+ 0 ] (+ 3) ∷ []

pentagon-convex : True (strictlyConvex? pentagon)
pentagon-convex = _

-- Its ear at v₂ = (4,0), and the remaining quadrilateral.
pentagon-ear : Ear (pt (+ 0) (+ 0)) (pt (+ 4) (+ 0)) (pt (+ 5) (+ 3)) (pt (+ 2) (+ 5) ∷ pt -[1+ 0 ] (+ 3) ∷ [])
pentagon-ear = ear (toWitness {a? = strictlyConvex? pentagon} pentagon-convex)

-- A pentagram in star order turns right at every vertex, and the reversed
-- order turns left at every vertex; neither is in convex position.
pentagram : List Point
pentagram = pt (+ 0) (+ 2) ∷ pt (+ 2) (+ 0) ∷ pt -[1+ 0 ] -[1+ 1 ] ∷ pt -[1+ 1 ] (+ 0) ∷ pt (+ 1) -[1+ 1 ] ∷ []

pentagram-not-convex : False (strictlyConvex? pentagram)
pentagram-not-convex = _

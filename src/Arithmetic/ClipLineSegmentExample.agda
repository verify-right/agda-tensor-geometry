{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.ClipLineSegment, Arithmetic.ClipConvGen and Arithmetic.ClipSegmentIn.
--
-- u = (1,0), c = 0: the line ⟨u,·⟩ = 0 is the y-axis and vd u (x,y) = −y.
-- The points (0,2), (0,1), (0,0) lie on it with vd = −2 ≤ −1 ≤ 0, so (0,1)
-- is a convex combination of the end points, with weights computed by `between`.
module Arithmetic.ClipLineSegmentExample where

open import Arithmetic.ClipLineSegment using (between)
open import Arithmetic.ClipZeroOrder using (vd)
open import Arithmetic.ConvexSplit using (Point; add; scale)
open import Arithmetic.ProjectionChain using (Vec; dot)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_; _≤_; _/_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Unit.Base using (tt)

u : Vec
u = 1ℚ , 0ℚ

2ℚ : ℚ
2ℚ = (+ 2) / 1

a z b : Point
a = 0ℚ , 2ℚ
z = 0ℚ , 1ℚ
b = 0ℚ , 0ℚ

-- the weights are (1/2, 1/2): (0,1) = 1/2 (0,2) + 1/2 (0,0)
weights : _
weights = between {u} {0ℚ} {a} {b} {z}
  (toWitness {a? = 0ℚ Q.<? 1ℚ * 1ℚ + 0ℚ * 0ℚ} tt) refl refl refl
  (toWitness {a? = vd u a Q.≤? vd u z} tt) (toWitness {a? = vd u z Q.≤? vd u b} tt)
  where open import Data.Rational.Base using (_*_; _+_)

α : ℚ
α = proj₁ weights

β : ℚ
β = proj₁ (proj₂ weights)

-- the weights computed by the proof
α≡ : α ≡ (+ 1) / 2
α≡ = refl

β≡ : β ≡ (+ 1) / 2
β≡ = refl

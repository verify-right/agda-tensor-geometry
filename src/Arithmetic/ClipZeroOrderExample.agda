{-# OPTIONS --safe --without-K #-}
-- u = (1,0), v = (0,−1). The vertical edges x = (0,1) and y = (0,−1) are
-- antiparallel and cross x y = 0 = cross y x, but ⟨v,x⟩ = −1 < 0 < 1 = ⟨v,y⟩, so
-- UOrd rules out "x before y" and allows "y before x". The sorted rotation of
-- the segment (1,0), (−1,0) has the one-element rising block (1,0).
module Arithmetic.ClipZeroOrderExample where

open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (TOrderedRotation; SortedRotation; t-ordered-rotation)
open import Arithmetic.ClipRotateSortedExample using (seg)
open import Arithmetic.ClipZeroOrder
open import Arithmetic.ProjectionChain using (Vec)
open import Data.Empty using (⊥)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; -_; _<_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

u x y : Vec
u = 1ℚ , 0ℚ
x = 0ℚ , 1ℚ
y = 0ℚ , - 1ℚ

x-before-y-fails : UOrd u x y → ⊥
x-before-y-fails o = o refl refl (toWitness {a? = vd u x Q.<? 0ℚ} tt) (toWitness {a? = 0ℚ Q.<? vd u y} tt)

y-before-x-ok : UOrd u y x
y-before-x-ok _ _ vy _ = Q.<-asym vy (toWitness {a? = 0ℚ Q.<? vd u y} tt)

rising-block : Rotation.U (SortedRotation.base (TOrderedRotation.sorted (t-ordered-rotation seg u))) ≡ (1ℚ , 0ℚ) ∷ []
rising-block = refl

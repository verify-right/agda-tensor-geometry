{-# OPTIONS --safe --without-K #-}
-- Computed check for Arithmetic.SeamCrossings: the line y = 1 crosses the
-- edge from (0,3) to (4,-1) at (2,1).
module Arithmetic.SeamCrossingsExample where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.ProjectionBlend using (AffineForm)
open import Arithmetic.SeamCrossings
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 0ℚ; _/_; _<_)
import Data.Rational.Properties as Q
open import Relation.Nullary.Decidable using (toWitness; True)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

u : Point
u = (+ 0) / 1 , (+ 1) / 1

c : ℚ
c = (+ 1) / 1

a b : Point
a = (+ 0) / 1 , (+ 3) / 1
b = (+ 4) / 1 , -[1+ 0 ] / 1

fa : 0ℚ < AffineForm.eval (form u c) a
fa = toWitness {a? = 0ℚ Q.<? AffineForm.eval (form u c) a} _

fb : AffineForm.eval (form u c) b < 0ℚ
fb = toWitness {a? = AffineForm.eval (form u c) b Q.<? 0ℚ} _

crossing-point : Crossing.point (crossing u c {a} {b} fa fb) ≡ ((+ 2) / 1 , (+ 1) / 1)
crossing-point = refl

{-# OPTIONS --safe --without-K #-}
-- u = (1,0) and the chord c = (0,−1) ⟂ u have along u c = 1 ≥ 0. The falling
-- vector x = (−1,0) precedes the chord and the rising vector y = (1,0)
-- follows it in the weak angular order.
module Arithmetic.ClipChordPositionExample where

open import Arithmetic.ClipChordPosition
open import Arithmetic.ProjectionChain using (Vec; dot; cross)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _≤_; _<_; -_)
import Data.Rational.Properties as Q
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Decidable using (toWitness)

u c x y : Vec
u = 1ℚ , 0ℚ
c = 0ℚ , - 1ℚ
x = - 1ℚ , 0ℚ
y = 1ℚ , 0ℚ

norm : 0ℚ < dot u u
norm = toWitness {a? = 0ℚ Q.<? dot u u} tt

perp : dot u c ≡ 0ℚ
perp = refl

along≥0 : 0ℚ ≤ along u c
along≥0 = toWitness {a? = 0ℚ Q.≤? along u c} tt

-- cross x c = 1 ≥ 0.
x-before-chord : 0ℚ ≤ cross x c
x-before-chord = proj₁ (chord-position {u} {c} norm perp along≥0) x (toWitness {a? = dot u x Q.≤? 0ℚ} tt)

-- cross c y = 1 ≥ 0.
chord-before-y : 0ℚ ≤ cross c y
chord-before-y = proj₂ (chord-position {u} {c} norm perp along≥0) y (toWitness {a? = 0ℚ Q.≤? dot u y} tt)

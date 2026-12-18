{-# OPTIONS --safe --without-K #-}
-- Strassen's scheme on a concrete integer pair: the seven-product formula and the standard product agree
-- by computation, and `strassen-correct` is the general statement over any commutative ring.
module Presentation.StrassenExample where

import Data.Integer.Properties as ZP
open import Data.Integer.Base using (+_)
open import Relation.Binary.PropositionalEquality as PE using (_≡_)
import Algebra.StrassenCorrect as SC
module Z = SC ZP.+-*-commutativeRing

x₀ y₀ : Z.M2
x₀ = Z.mat (+ 1) (+ 2) (+ 3) (+ 4)
y₀ = Z.mat (+ 5) (+ 6) (+ 7) (+ 8)

example : Z.strassen x₀ y₀ ≡ Z.mat (+ 19) (+ 22) (+ 43) (+ 50)
example = PE.refl

-- The general theorem, instantiated over ℤ.
agrees : Z.strassen x₀ y₀ Z.≋ Z.standard x₀ y₀
agrees = Z.strassen-correct x₀ y₀

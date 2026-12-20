{-# OPTIONS --safe --without-K #-}
-- Two binary digits. The four slopes are the low digits in base four
-- plus 16 times the squared norm. There are four starts for each slope.
module Arithmetic.TriangleExample where

open import Arithmetic.Paraboloid 1 using (code)
open import Arithmetic.TrianglePacking 1 2 using (count; width; module Witness)
open import Data.Fin.Base using (zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
import Data.Rational.Properties as Q

private
  R = CommutativeRing.commutativeSemiring Q.+-*-commutativeRing
open import Arithmetic.TriangleSelection R using (triangle; label)
open import Tensor.Restriction R using (Restricts)

first-slope : code 2 zero ≡ 0
first-slope = refl

second-slope : code 2 (suc zero) ≡ 20
second-slope = refl

third-slope : code 2 (suc (suc zero)) ≡ 17
third-slope = refl

fourth-slope : code 2 (suc (suc (suc zero))) ≡ 37
fourth-slope = refl

labels : count ≡ 16
labels = refl

restriction : Restricts (triangle width) (label count)
restriction = Witness.packing R

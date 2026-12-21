{-# OPTIONS --safe --without-K #-}
-- One power and cutoff 6 use 7⁴ = 2401 copies on a five-leg square.
module Arithmetic.SquarePowerRestrictionExample where

open import Data.Nat.Base using (suc; _*_; _^_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Arithmetic.SquarePowerRestriction +-*-commutativeRing using (cutoff)

copies : suc (1 * cutoff 1) ^ 4 ≡ 2401
copies = refl

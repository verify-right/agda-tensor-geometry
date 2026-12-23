{-# OPTIONS --safe --without-K #-}
-- ℚ as an ordered domain (Arithmetic.OrderedDomain): the base of the radical tower.
module Arithmetic.RationalOrderedDomain where

open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.RationalSquareOrder using (mul⁺)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _+_; _*_; -_; _≤_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_)

ℚ-domain : OrderedDomain
ℚ-domain = record
  { Carrier = ℚ ; _+_ = _+_ ; _*_ = _*_ ; -_ = -_ ; 0# = 0ℚ ; 1# = 1ℚ ; _≤_ = _≤_
  ; isCommutativeRing = CommutativeRing.isCommutativeRing Q.+-*-commutativeRing
  ; isDecTotalOrder = Q.≤-isDecTotalOrder
  ; +-mono-≤ = Q.+-mono-≤
  ; mul⁺ = mul⁺
  ; no-zero-divisors = Q.p*q≡0⇒p≡0∨q≡0 }
  where open import Algebra.Bundles using (CommutativeRing)

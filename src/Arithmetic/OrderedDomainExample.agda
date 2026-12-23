{-# OPTIONS --safe --without-K #-}
-- Examples for Arithmetic.OrderedDomain and Arithmetic.RationalOrderedDomain:
-- sqrt-monotone in the instance ℚ.
module Arithmetic.OrderedDomainExample where

open import Arithmetic.OrderedDomain using (module Lemmas)
open import Arithmetic.RationalOrderedDomain using (ℚ-domain)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_; _+_; _≤_)
import Data.Rational.Properties as Q
open import Relation.Nullary.Decidable using (toWitness)
open Lemmas ℚ-domain using (sqrt-monotone)

two three : ℚ
two = 1ℚ + 1ℚ
three = 1ℚ + two

-- 0 ≤ 2, 0 ≤ 3 and 2² ≤ 3² give 2 ≤ 3.
2≤3 : two ≤ three
2≤3 = sqrt-monotone (toWitness {a? = 0ℚ Q.≤? two} _) (toWitness {a? = 0ℚ Q.≤? three} _) (toWitness {a? = two * two Q.≤? three * three} _)
  where open import Data.Rational.Base using (0ℚ)

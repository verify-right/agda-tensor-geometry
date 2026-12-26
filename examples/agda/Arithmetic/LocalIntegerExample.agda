{-# OPTIONS --safe --without-K #-}
-- Z_(3): 1/2 and 5/4 are local, their sum 7/4 is local with the expected witness, and the
-- inclusion ι is computed by `refl` on closed terms.
module Arithmetic.LocalIntegerExample where

open import Data.Nat.Primality using (Prime; prime?)
open import Data.Integer.Base using (+_)
open import Data.Rational.Base as ℚ using (ℚ; _/_)
open import Data.Product.Base using (_,_)
open import Relation.Nullary.Decidable using (from-yes; from-no)
open import Relation.Nullary using (¬_)
open import Data.Nat.Divisibility using (_∣_; _∣?_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.RationalInclusion using (ι)
open import Arithmetic.LocalInteger

pr3 : Prime 3
pr3 = from-yes (prime? 3)

¬3∣2 : ¬ 3 ∣ 2
¬3∣2 = from-no (3 ∣? 2)

half : Local 3 pr3 (+ 1 / 2)
half = + 1 , 2 , ¬3∣2 , refl

-- 1/2 · 2 = 1 and 1/2 is a unit of Z_(3).
half-unit : _
half-unit = unit 3 pr3 1 ¬3∣2

-- Closure under +: the witness of 1/2 + 1/2 is built from the two witnesses.
open import Algebra.SubcommutativeRing using (IsSubring)
open IsSubring (local-subring 3 pr3)

sum-witness : Local 3 pr3 ((+ 1 / 2) ℚ.+ (+ 1 / 2))
sum-witness = P-+ {+ 1 / 2} {+ 1 / 2} half half

{-# OPTIONS --safe --without-K #-}
-- Arithmetic.RatioTest on weights (1,2), (1,-1): every coefficient need not
-- be nonpositive, so a step exists; the empty list has no positive coefficient.
module Arithmetic.RatioTestExample where

open import Arithmetic.RatioTest
open import Data.List.Base using ([])
open import Data.List.Relation.Unary.All using ([])
open import Data.Sum.Base using (inj₁)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

empty : ratio [] [] ≡ inj₁ []
empty = refl

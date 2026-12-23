{-# OPTIONS --safe --without-K #-}
-- 4!/(2!·1!·1!) = 12, computed as C(4,2)·C(2,1)·C(1,1)·1.
module Arithmetic.MultinomialExample where

open import Data.Nat.Base
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.Multinomial

value : multinomial (2 ∷ 1 ∷ 1 ∷ []) ≡ 12
value = refl

identity : multinomial (2 ∷ 1 ∷ 1 ∷ []) * product-factorials (2 ∷ 1 ∷ 1 ∷ []) ≡ 4 !
identity = multinomial-factorial (2 ∷ 1 ∷ 1 ∷ [])

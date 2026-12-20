{-# OPTIONS --safe --without-K #-}
-- Executable instance of Arithmetic.UnitMapPrefix over the integers.
module Arithmetic.UnitMapPrefixExample where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeSemiring)
open import Data.List.Base using ([]; _∷_)
open import Data.Fin.Base using (zero; suc)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Algebra.Bundles using (CommutativeSemiring)

open import Arithmetic.UnitMapPrefix +-*-commutativeSemiring

-- The swap matrix on shape (2 ∷ []): act (swap ∷ []) exchanges the two
-- entries of a vector.
swap : Matrix 2 2
swap zero (suc zero) = + 1
swap (suc zero) zero = + 1
swap _ _ = + 0

As : Maps (2 ∷ []) (2 ∷ [])
As = swap ∷ []

vec : Tensor (2 ∷ [])
vec (zero , tt)     = + 3
vec (suc zero , tt) = + 5

-- act As vec swaps the entries: act As vec (0,tt) = vec (1,tt) = 5.
_ : act As vec (zero , tt) ≡ + 5
_ = refl

-- Extending both the matrix family and the tensor by 2 fresh unit
-- legs and acting afterwards agrees, at every inserted index, with
-- acting first and extending the result (`act-unitMaps-extend`).
_ : act (unitMaps 2 As) (extend 2 vec) (insert 2 (zero , tt)) ≡ extend 2 (act As vec) (insert 2 (zero , tt))
_ = act-unitMaps-extend 2 As vec (insert 2 (zero , tt))

-- Both sides compute to the same scalar, 5.
_ : act (unitMaps 2 As) (extend 2 vec) (insert 2 (zero , tt)) ≡ + 5
_ = refl

{-# OPTIONS --safe --without-K #-}
-- Executable instance of Arithmetic.UnitPrefix over the integers,
-- including the empty original shape.
module Arithmetic.UnitPrefixExample where

open import Data.Integer.Base using (ℤ; +_)
open import Data.Integer.Properties using (+-*-commutativeSemiring)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (zero; suc)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary.Negation using (¬_)

open import Algebra.Bundles using (CommutativeSemiring)
open CommutativeSemiring +-*-commutativeSemiring using (_≈_; 0#)

open import Arithmetic.UnitPrefix +-*-commutativeSemiring

-- A tensor on the empty shape: the single scalar 5.
scalar : Tensor []
scalar tt = + 5

-- Extend it by 3 fresh unit legs; every index of the extended shape
-- reads back the same scalar.
_ : extend 3 scalar (insert 3 tt) ≡ + 5
_ = refl

-- A rank-1 tensor on shape (2 ∷ []), nonzero at index 0.
vec : Tensor (2 ∷ [])
vec (zero , tt)     = + 7
vec (suc zero , tt) = + 0

nz : ¬ (vec (zero , tt) ≈ + 0)
nz ()

-- Extending by 2 fresh unit legs keeps the entry at the inserted
-- index nonzero.
_ : ¬ (extend 2 vec (insert 2 (zero , tt)) ≈ + 0)
_ = extend-preserves-nonzero 2 vec (zero , tt) nz

{-# OPTIONS --safe --without-K #-}
-- Inputs of `Arithmetic.SquareValuePlaced.value` over ℚ at q = 1: the matrix [1] is its own
-- entrywise inverse, and `square [1]` is the tensor with the single entry 1 (nonzero).
-- The full statement also needs a separated alphabet of length 4q − 3 for every q and the
-- placement laws (fields of the module); they are not instantiated here.
module Arithmetic.SquareValuePlacedExample where

open import Data.Fin.Base using (Fin; zero)
open import Data.List.Base using ([])
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ; 1ℚ; _*_)
open import Data.Rational.Properties using (+-*-commutativeRing)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (Matrix)
open import Arithmetic.SquareAlphabet (CommutativeRing.commutativeSemiring +-*-commutativeRing)
  using (square)

C : Matrix 1 1
C _ _ = 1ℚ

inv : ∀ i j → C i j * C i j ≡ 1ℚ
inv _ _ = refl

entry : square C (zero , zero , zero , zero , tt) ≡ 1ℚ
entry = refl

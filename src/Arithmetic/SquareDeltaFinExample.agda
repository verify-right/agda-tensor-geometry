{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareDeltaFin` over ℤ. Equal Fin indices give +1; unequal indices give +0.
-- Both comparisons are definitional, so they hold by `refl`.
module Arithmetic.SquareDeltaFinExample where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Data.Integer.Properties using (+-*-commutativeRing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Matrix.Base (CommutativeRing.semiring +-*-commutativeRing) using (I)
open import Arithmetic.SquareLeadingTerm using (module Leading)
open Leading +-*-commutativeRing using (δ)
open import Arithmetic.SquareDeltaFin +-*-commutativeRing using (δ≈I)

i0 i1 : Fin 2
i0 = zero
i1 = suc zero

-- δ(0, 0) = 1 = I₀₀.
equal : δ (toℕ i0) (toℕ i0) ≡ I i0 i0
equal = refl

-- δ(0, 1) = 0 = I₀₁.
unequal : δ (toℕ i0) (toℕ i1) ≡ I i0 i1
unequal = refl

-- The same two equations are the instances of `δ≈I` at these indices.
equal-lemma : δ (toℕ i0) (toℕ i0) ≡ I i0 i0
equal-lemma = δ≈I i0 i0

unequal-lemma : δ (toℕ i0) (toℕ i1) ≡ I i0 i1
unequal-lemma = δ≈I i0 i1

{-# OPTIONS --safe --without-K #-}
-- Computed ranks of small rational matrices and the rank inequalities
-- of `Arithmetic.RationalRankMono`.
module Arithmetic.RationalRankComputeExample where

open import Data.Nat.Base using (ℕ; _≤_; s≤s; z≤n)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Rational.Base using (ℚ; _/_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
import Data.Rational.Properties as Q
open import Matrix.Base (CommutativeRing.semiring Q.+-*-commutativeRing) using (Matrix; _·_)
open import Arithmetic.RationalRankCompute
open import Arithmetic.RationalRankMono

-- Rows (1, 2, 3), (2, 4, 6), (1/2, 1, 0): the second row is twice the first.
E : Matrix 3 3
E zero zero = + 1 / 1
E zero (suc zero) = + 2 / 1
E zero (suc (suc _)) = + 3 / 1
E (suc zero) zero = + 2 / 1
E (suc zero) (suc zero) = + 4 / 1
E (suc zero) (suc (suc _)) = + 6 / 1
E (suc (suc _)) zero = + 1 / 2
E (suc (suc _)) (suc zero) = + 1 / 1
E (suc (suc _)) (suc (suc _)) = + 0 / 1

rank-E : rank-value E ≡ 2
rank-E = refl

-- Index maps: duplicate the first row; keep columns 0 and 1.
f : Fin 2 → Fin 3
f _ = zero

g : Fin 2 → Fin 3
g zero = zero
g (suc _) = suc zero

F : Matrix 2 2
F i j = E (f i) (g j)

rank-F : rank-value F ≡ 1
rank-F = refl

-- Reindexing does not increase rank (R2 corollary).
F≤E : rank-value F ≤ rank-value E
F≤E = rank-reindex f g E
        (rank-certificate E) (rank-certificate F)

-- A product bound: rk(E·E) ≤ rk E.
EE≤E : rank-value (E · E) ≤ rank-value E
EE≤E = rank-mul-left E E (rank-certificate E) (rank-certificate (E · E))

rank-EE : rank-value (E · E) ≡ 2
rank-EE = refl

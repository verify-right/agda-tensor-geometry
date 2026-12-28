{-# OPTIONS --safe --without-K #-}
-- Torsion of a cokernel counted by minors: rank-deficient and rectangular cases.
module Arithmetic.TorsionDeterminantalDivisorExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring Z.+-*-commutativeRing) using (Matrix)
open import Integer.Smith using (smith)
open import Arithmetic.IntegerRational using (ι)
open import Arithmetic.RationalRank using (Rank; smith-rank)
open import Arithmetic.TorsionSubgroup using (TorsionCount; smith-torsion)
open import Arithmetic.TorsionDeterminantalDivisor using (minors-gcd; count-by-minors)

-- Rank 1: coker A ≅ ℤ/2 ⊕ ℤ. The only 2×2 minor is 0, so the minors of size min(m,n) do not count the torsion.
A : Matrix 2 2
A zero zero = + 2
A zero (suc _) = + 4
A (suc _) zero = + 4
A (suc _) (suc _) = + 8

rank-one : Rank (λ i j → ι (A i j)) 1
rank-one = smith-rank (smith A)

entries : minors-gcd A 1 ≡ 2
entries = refl

full-size : minors-gcd A 2 ≡ 0
full-size = refl

torsion-two : TorsionCount A 2
torsion-two = smith-torsion (smith A)

-- No other count is possible.
only-two : ∀ {h} → TorsionCount A h → h ≡ 2
only-two = count-by-minors A rank-one

-- Rows (2,0,0) and (0,3,5): coker B ≅ ℤ/2, and the 2×2 minors 6, 10, 0 have gcd 2.
B : Matrix 2 3
B zero zero = + 2
B (suc zero) (suc zero) = + 3
B (suc zero) (suc (suc zero)) = + 5
B _ _ = + 0

minors : minors-gcd B 2 ≡ 2
minors = refl

torsion-B : TorsionCount B 2
torsion-B = smith-torsion (smith B)

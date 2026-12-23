{-# OPTIONS --safe --without-K #-}
-- Over 𝔽₅ the row swap S satisfies S·S = I, so it preserves rank on both sides.
module Arithmetic.RankInvarianceExample where

open import Data.Nat.Primality using (Prime; prime?)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Properties using (_≟_)
open import Relation.Nullary.Decidable using (toWitness)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

prime5 : Prime 5
prime5 = toWitness {a? = prime? 5} _

import Arithmetic.FinPrimeField 3 prime5 as F5
open F5 using (𝟘; 𝟙; isCommutativeRing; inverse; nontrivial)
open import LinearAlgebra.Elimination isCommutativeRing _≟_ inverse using (Matrix; module Solve)
open import LinearAlgebra.ImageCount isCommutativeRing inverse nontrivial using (_∙_)
open import LinearAlgebra.RankTranspose isCommutativeRing inverse nontrivial using (Id)
open import Arithmetic.RankInvariance isCommutativeRing inverse nontrivial

S : Matrix 2 2
S zero zero = 𝟘
S zero (suc zero) = 𝟙
S (suc zero) zero = 𝟙
S (suc zero) (suc zero) = 𝟘

S² : ∀ i j → (S ∙ S) i j ≡ Id 2 i j
S² zero zero = refl
S² zero (suc zero) = refl
S² (suc zero) zero = refl
S² (suc zero) (suc zero) = refl

swap-rank : (A : Matrix 2 3) → Solve.rank (S ∙ A) ≡ Solve.rank A
swap-rank A = rank-left S S A S²

swap-rank-right : (A : Matrix 3 2) → Solve.rank (A ∙ S) ≡ Solve.rank A
swap-rank-right A = rank-right A S S S²

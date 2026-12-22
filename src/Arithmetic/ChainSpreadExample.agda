{-# OPTIONS --safe --without-K #-}
-- Computed checks for Arithmetic.ChainSpread.
--
-- Increments 1, 1, −2 (two rises, one fall) form a closed chain with
-- vertices 0, 1, 2, 0: spread 2 and absolute sum 4. The increments
-- −1, 2, −1 have the opposite sign pattern. Both satisfy the theorem
-- `spread-twice`, and the equalities also hold by computation.
module Arithmetic.ChainSpreadExample where

open import Arithmetic.ChainSpread
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Rational.Base using (ℚ; 0ℚ; _+_; _≤_; _/_)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

one minusOne two minusTwo : ℚ
one      = (+ 1) / 1
two      = (+ 2) / 1
minusOne = (-[1+ 0 ]) / 1
minusTwo = (-[1+ 1 ]) / 1

0≤one : 0ℚ ≤ one
0≤one = Q.nonNegative⁻¹ one

0≤two : 0ℚ ≤ two
0≤two = Q.nonNegative⁻¹ two

minusOne≤0 : minusOne ≤ 0ℚ
minusOne≤0 = Q.nonPositive⁻¹ minusOne

minusTwo≤0 : minusTwo ≤ 0ℚ
minusTwo≤0 = Q.nonPositive⁻¹ minusTwo

-- Two rises, one fall.
riseRiseFall : List ℚ
riseRiseFall = (one ∷ one ∷ []) ++ (minusTwo ∷ []) ++ []

closed₁ : sumℚ riseRiseFall ≡ 0ℚ
closed₁ = refl

shape₁ : Unimodal riseRiseFall
shape₁ = pnp (0≤one ∷ 0≤one ∷ []) (minusTwo≤0 ∷ []) []

twice₁ : spread 0ℚ riseRiseFall + spread 0ℚ riseRiseFall ≡ absSum riseRiseFall
twice₁ = spread-twice shape₁ closed₁ 0ℚ

spread₁ : spread 0ℚ riseRiseFall ≡ two
spread₁ = refl

-- Fall, rise, fall: the opposite sign pattern.
fallRiseFall : List ℚ
fallRiseFall = (minusOne ∷ []) ++ (two ∷ []) ++ (minusOne ∷ [])

shape₂ : Unimodal fallRiseFall
shape₂ = npn (minusOne≤0 ∷ []) (0≤two ∷ []) (minusOne≤0 ∷ [])

twice₂ : spread one fallRiseFall + spread one fallRiseFall ≡ absSum fallRiseFall
twice₂ = spread-twice shape₂ refl one

-- A segment traversed there and back: the middle block is empty.
thereAndBack : List ℚ
thereAndBack = (one ∷ []) ++ (minusOne ∷ []) ++ []

twice₃ : spread 0ℚ thereAndBack + spread 0ℚ thereAndBack ≡ absSum thereAndBack
twice₃ = spread-twice (pnp (0≤one ∷ []) (minusOne≤0 ∷ []) []) refl 0ℚ

-- The extreme values are vertices of the chain, and bound all vertices.
chain₁ : chain 0ℚ riseRiseFall ≡ 0ℚ ∷ one ∷ two ∷ 0ℚ ∷ []
chain₁ = refl

max₁ : All (_≤ vmax 0ℚ riseRiseFall) (chain 0ℚ riseRiseFall)
max₁ = vmax-ub 0ℚ riseRiseFall

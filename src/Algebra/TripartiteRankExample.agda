{-# OPTIONS --safe --without-K #-}
-- 2×2×2: the 2-cycles are spanned by the parity table (-1)^(x+y+z), so the nullity of the 8×12 margin
-- matrix is 1. The Smith form of that matrix is not evaluated by normalisation (too slow); the claim is
-- stated as a type, and the parity table is checked to be a 2-cycle.
module Algebra.TripartiteRankExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base using (+_; -[1+_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Algebra.TripartiteSmith as TS
import Algebra.TripartiteMargins as TM
open TS 2 2 2
open TM 2 2 2

Nullity-2-2-2 : Set
Nullity-2-2-2 = nullity ≡ 1

parity : Table
parity zero zero zero = + 1
parity zero zero (suc zero) = -[1+ 0 ]
parity zero (suc zero) zero = -[1+ 0 ]
parity zero (suc zero) (suc zero) = + 1
parity (suc zero) zero zero = -[1+ 0 ]
parity (suc zero) zero (suc zero) = + 1
parity (suc zero) (suc zero) zero = + 1
parity (suc zero) (suc zero) (suc zero) = -[1+ 0 ]

parity-cycle : Cycle parity
parity-cycle (e₂₃ zero zero) = refl
parity-cycle (e₂₃ zero (suc zero)) = refl
parity-cycle (e₂₃ (suc zero) zero) = refl
parity-cycle (e₂₃ (suc zero) (suc zero)) = refl
parity-cycle (e₁₃ zero zero) = refl
parity-cycle (e₁₃ zero (suc zero)) = refl
parity-cycle (e₁₃ (suc zero) zero) = refl
parity-cycle (e₁₃ (suc zero) (suc zero)) = refl
parity-cycle (e₁₂ zero zero) = refl
parity-cycle (e₁₂ zero (suc zero)) = refl
parity-cycle (e₁₂ (suc zero) zero) = refl
parity-cycle (e₁₂ (suc zero) (suc zero)) = refl

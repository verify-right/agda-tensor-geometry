{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquarePairedTarget` over ℕ. At q = 1 the only index is matched.
-- At q = 2 a matched index is 1 and a primary mismatch is 0.
module Arithmetic.SquarePairedTargetExample where

open import Data.Nat.Properties using (+-*-semiring)
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.SquarePairedTarget +-*-semiring using (U)

c₁ : Fin 1 → Fin 1 → Fin 1
c₁ = combine {1} {1}

c₂ : Fin 2 → Fin 2 → Fin 4
c₂ = combine {2} {2}

-- q = 1. Fin 1 has one element, so both pairs match.
one : U {1} (c₁ zero zero , c₁ zero zero , c₁ zero zero , c₁ zero zero , zero , tt) ≡ 1
one = refl

-- q = 2. Both output pairs carry the same decoded labels.
matched : U {2}
  (c₂ zero (suc zero) , c₂ zero (suc zero) , c₂ (suc zero) zero , c₂ (suc zero) zero , zero , tt) ≡ 1
matched = refl

-- The outer labels of the a-pair are 0 and 1. The b-pair matches.
miss : U {2}
  (c₂ zero (suc zero) , c₂ (suc zero) (suc zero) , c₂ zero zero , c₂ zero zero , zero , tt) ≡ 0
miss = refl

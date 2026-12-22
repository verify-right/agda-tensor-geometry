{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.SquareDiagonalPairs` over ℕ at q = 2. A fully matched index of the legwise product gives a
-- matched index of `SquarePairedTarget.output`, value 1; a primary mismatch on the a-pair gives value 0.
module Arithmetic.SquareDiagonalPairsExample where

open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Fin.Base using (Fin; zero; suc; combine)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
import Tensor.Legwise
open Tensor.Legwise.Ops +-*-commutativeSemiring using (kron)
open import Arithmetic.SquareDiagonalPairs +-*-commutativeSemiring using (pairₐ; pairᵦ; zip-pairs)

c₂ : Fin 2 → Fin 2 → Fin 4
c₂ = combine {2} {2}

-- Every index of the product shape at q = 2, with the a-pair and b-pair each matched.
matched : kron (zip-pairs 2) (pairₐ 2) (pairᵦ 2)
  (c₂ zero zero , c₂ zero zero , c₂ (suc zero) (suc zero) , c₂ (suc zero) (suc zero) , zero , tt) ≡ 1
matched = refl

-- The a-pair's outer labels, 0 and 1, mismatch; the b-pair matches.
mismatch : kron (zip-pairs 2) (pairₐ 2) (pairᵦ 2)
  (c₂ zero zero , c₂ (suc zero) zero , c₂ zero zero , c₂ zero zero , zero , tt) ≡ 0
mismatch = refl

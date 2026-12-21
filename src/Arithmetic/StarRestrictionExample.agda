{-# OPTIONS --safe --without-K #-}
module Arithmetic.StarRestrictionExample where

open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Fin.Base using (zero; suc; fromℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.StarRestriction +-*-commutativeSemiring
open import Tensor.Finite +-*-commutativeSemiring using (Tensor; act)
open import Tensor.Restriction +-*-commutativeSemiring using (maps)

T : Tensor (2 ∷ 3 ∷ [])
T (suc zero , suc (suc zero) , tt) = 7
T _ = 0

prepared : Tensor (1 ∷ 2 ∷ 3 ∷ [])
prepared = act (maps (prepare T)) (star (2 ∷ 3 ∷ []))

hit : prepared (zero , fromℕ 1 , fromℕ 2 , tt) ≡ 7
hit = refl

miss : prepared (zero , zero , fromℕ 2 , tt) ≡ 0
miss = refl

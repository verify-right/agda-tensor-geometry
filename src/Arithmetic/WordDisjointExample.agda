{-# OPTIONS --safe --without-K #-}
-- Alphabets d = e = 1, length n = 1. The words true and false embed the only
-- block index to different coordinates.
module Arithmetic.WordDisjointExample where

open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Bool.Base using (true; false)
open import Data.Fin.Base using (zero)
open import Data.Vec.Base using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Arithmetic.GroupedWordProjection +-*-commutativeSemiring using (emb)
open import Arithmetic.WordDisjoint +-*-commutativeSemiring

true-false : emb {1} {1} (true ∷ []) zero ≢ emb {1} {1} (false ∷ []) zero
true-false = disjoint {d = 1} {e = 1} {w = true ∷ []} {w' = false ∷ []} {x = zero} {x' = zero} (λ ())

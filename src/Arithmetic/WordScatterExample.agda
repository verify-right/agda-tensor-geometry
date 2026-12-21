{-# OPTIONS --safe --without-K #-}
-- Over ℕ with d = e = 1, n = 1 and word true ∷ []: the only block index is
-- zero, and selection · scatter has entry 1 there.
module Arithmetic.WordScatterExample where

open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Bool.Base using (true)
open import Data.Vec.Base using ([]; _∷_)
open import Data.Fin.Base using (zero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.Base (CommutativeSemiring.semiring +-*-commutativeSemiring) using (_·_)
open import Arithmetic.WordScatter +-*-commutativeSemiring

diagonal-one :
  (selection {1} {1} (true ∷ []) · scatter {1} {1} (true ∷ [])) zero zero ≡ 1
diagonal-one = refl

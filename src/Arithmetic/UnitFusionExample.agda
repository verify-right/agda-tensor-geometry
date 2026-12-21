{-# OPTIONS --safe --without-K #-}
-- Alphabet 2 contributes two copies of 1. Alphabet 0 contributes none.
-- One external letter retains the single matching diagonal entry.
module Arithmetic.UnitFusionExample where

open import Data.Fin.Base using (zero)
open import Data.List.Base using ([] ; _∷_)
open import Data.Nat.Properties using (+-*-commutativeSemiring)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Algebra.Bundles using (CommutativeSemiring)
open CommutativeSemiring +-*-commutativeSemiring using (_*_)
open import Matrix.Base (CommutativeSemiring.semiring +-*-commutativeSemiring) using (sum)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Arithmetic.UnitFusion +-*-commutativeSemiring

two : Δ 2 [] tt ≡ 2
two = refl

none : Δ 0 [] tt ≡ 0
none = refl

letter : sum {2} (λ i → Δ 2 (2 ∷ 2 ∷ []) (i , zero , tt) * Δ 2 (2 ∷ []) (i , tt)) ≡ 1
letter = refl

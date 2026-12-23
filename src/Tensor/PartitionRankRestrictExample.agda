{-# OPTIONS --safe --without-K #-}
-- Restriction of a partition-rank certificate over 𝔽₂.
-- Adding the two coordinates of the first leg of the inner-product tensor (2,2,1) gives a tensor of
-- shape (1,2,1) that still has a certificate of length 1.
module Tensor.PartitionRankRestrictExample where

open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Fin.Base using (zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; _⊕_; _⊗_; ⊖_; isField)
open import Tensor.PartitionRankExample using (ring; inner; inner-PR1)

private
  S = CommutativeRing.commutativeSemiring ring

open import Tensor.Finite S using (Maps; act; _∷_; []) renaming (I to idM)
open import Tensor.PartitionRankRestrict S
open import Tensor.PartitionRank S using (PR)


Λ : Maps (1 ∷ 2 ∷ 1 ∷ []) (2 ∷ 2 ∷ 1 ∷ [])
Λ = (λ _ _ → i) ∷ idM ∷ idM ∷ []

restricted-PR1 : PR 1 (act Λ inner)
restricted-PR1 = PR-restrict Λ inner-PR1

-- The restricted tensor at (0,1,0) is inner(0,1,0) + inner(1,1,0) = 0 + 1.
value : act Λ inner (zero , suc zero , zero , tt) ≡ i
value = refl

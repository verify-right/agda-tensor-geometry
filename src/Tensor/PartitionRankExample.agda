{-# OPTIONS --safe --without-K #-}
-- Partition-rank certificates over 𝔽₂.
--
-- T(a,b,c) = δ_ab on legs of dimensions 2, 2, 1 is the bilinear map (x,y) ↦ x₁y₁ + x₂y₂.
-- One term suffices: S = {first, second}, a(a,b) = δ_ab, and b the constant 1 on the third leg.
-- Every tensor with two slices on its first leg has a certificate of length 2 (`PR-rows`).
module Tensor.PartitionRankExample where

open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Freyd.F2 using (F; o; i; _⊕_; _⊗_; ⊖_; isField)

ring : CommutativeRing 0ℓ 0ℓ
ring = record { Carrier = F ; _≈_ = _≡_ ; _+_ = _⊕_ ; _*_ = _⊗_ ; -_ = ⊖_ ; 0# = o ; 1# = i ; isCommutativeRing = isField }

open import Tensor.PartitionRank (CommutativeRing.commutativeSemiring ring)
open import Tensor.Finite (CommutativeRing.commutativeSemiring ring) using (Tensor)

inner : Tensor (2 ∷ 2 ∷ 1 ∷ [])
inner (zero , (zero , _)) = i
inner (suc zero , (suc zero , _)) = i
inner _ = o

innerTerm : Term (2 ∷ 2 ∷ 1 ∷ [])
innerTerm = record
  { mask = true , true , false , tt ; nonempty = tt
  ; a = λ { (zero , (zero , _)) → i ; (suc zero , (suc zero , _)) → i ; _ → o }
  ; b = λ _ → i }

inner-PR1 : PR 1 inner
inner-PR1 = cons innerTerm (nil (λ _ → refl)) λ
  { (zero , (zero , (zero , tt))) → refl
  ; (zero , (suc zero , (zero , tt))) → refl
  ; (suc zero , (zero , (zero , tt))) → refl
  ; (suc zero , (suc zero , (zero , tt))) → refl }

-- Rows bound the length.
inner-rows : PR 2 inner
inner-rows = PR-rows 2 inner

-- Lengths add.
inner-sum : PR 2 (λ x → inner x ⊕ inner x)
inner-sum = PR-+ inner-PR1 inner-PR1

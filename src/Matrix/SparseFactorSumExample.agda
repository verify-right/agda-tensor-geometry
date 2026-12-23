{-# OPTIONS --safe --without-K #-}
-- Rectangular block-diagonal sums over ℤ: M = [[1,6],[1,1]] is `SF 1 1` and `SFτ 1 1`; N = [5, 5] (1×2) is
-- `SF 1 0` and `SFτ 1 0` (rank one, no sparse part). Then dsum M N is 3×4, `SF 2 1` and `SFτ 2 1`.
module Matrix.SparseFactorSumExample where

open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Nat.Base using (z≤n; s≤s; _+_; _⊔_)
open import Data.Fin.Base using (zero; suc)
open import Data.Product.Base using (_,_)
open import Data.List.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Matrix.SparseFactor ℤP.+-*-commutativeRing
open import Matrix.SparseFactorSum ℤP.+-*-commutativeRing using (dsum; ⊕-Tot; ⊕-Per)
open import Matrix.SparseFactorExample using (M; ex; N)
open import Matrix.SparseFactorPerExample using (ex-per)

exN : SF 1 0 N
exN = record
  { S = λ _ _ → + 0 ; U = λ _ _ → + 1 ; V = λ _ _ → + 5 ; L = [] ; bud = z≤n
  ; off = λ _ _ _ → refl ; eq = λ { zero zero → refl ; zero (suc zero) → refl } }

exN-per : SFτ 1 0 N
exN-per = record
  { S = λ _ _ → + 0 ; U = λ _ _ → + 1 ; V = λ _ _ → + 5 ; L = [] ; bud = (λ _ → z≤n) , (λ _ → z≤n)
  ; off = λ _ _ _ → refl ; eq = λ { zero zero → refl ; zero (suc zero) → refl } }

sum-tot : SF (1 + 1) (1 + 0) (dsum M N)
sum-tot = ⊕-Tot ex exN

sum-per : SFτ (1 + 1) (1 ⊔ 0) (dsum M N)
sum-per = ⊕-Per ex-per exN-per

-- Entries of the sum: the blocks and the zero corners.
corner : dsum M N (suc (suc zero)) (suc (suc zero)) ≡ + 5
corner = refl

zero-block : dsum M N zero (suc (suc zero)) ≡ + 0
zero-block = refl

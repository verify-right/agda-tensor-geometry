{-# OPTIONS --safe --without-K #-}
-- Example for `Matrix.SparseFactorPer` over ℤ: M = [[1, 6], [1, 1]] = (1,1)ᵀ·(1,1) + 5·e₀₁ has one sparse position
-- in every row and column (`SFτ 1 1`), and M·M is `SFτ 2 1` by `mult-Per`.
module Matrix.SparseFactorPerExample where

open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Nat.Base using (z≤n; s≤s; _+_; _*_)
open import Data.Fin.Base using (zero; suc)
open import Data.Product.Base using (_,_)
open import Data.List.Base using (_∷_; [])
open import Data.List.Relation.Unary.Any using (here)
open import Relation.Nullary.Negation using (contradiction)
open import Relation.Binary.PropositionalEquality using (refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ℤP.+-*-commutativeRing) using (Matrix; _·_)
open import Matrix.SparseFactor ℤP.+-*-commutativeRing
open import Matrix.SparseFactorPer ℤP.+-*-commutativeRing using (mult-Per)
open import Matrix.SparseFactorExample using (M)

ex-per : SFτ 1 1 M
ex-per = record
  { S = λ { zero (suc zero) → + 5 ; _ _ → + 0 }
  ; U = λ _ _ → + 1 ; V = λ _ _ → + 1
  ; L = (zero , suc zero) ∷ []
  ; bud = (λ { zero → s≤s z≤n ; (suc zero) → z≤n }) , (λ { zero → z≤n ; (suc zero) → s≤s z≤n })
  ; off = λ { zero zero nin → refl ; zero (suc zero) nin → contradiction (here refl) nin
            ; (suc zero) zero nin → refl ; (suc zero) (suc zero) nin → refl }
  ; eq = λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → refl ; (suc zero) (suc zero) → refl } }

ex-product-per : SFτ (1 + 1) (1 * 1) (M · M)
ex-product-per = mult-Per ex-per ex-per

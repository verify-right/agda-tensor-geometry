{-# OPTIONS --safe --without-K #-}
-- Example for `Matrix.SparseFactorSelect`: exchanging both rows and both columns of
-- M = [[1, 6], [1, 1]] keeps `SFτ 1 1`. The map flip is its own partial inverse.
module Matrix.SparseFactorSelectExample where

open import Data.Integer.Base using (ℤ; +_)
import Data.Integer.Properties as ℤP
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Matrix.SparseFactor ℤP.+-*-commutativeRing
open import Matrix.SparseFactorSelect ℤP.+-*-commutativeRing using (select-Per)
open import Matrix.SparseFactorPerExample using (ex-per)
open import Matrix.SparseFactorExample using (M)

flip : Fin 2 → Fin 2
flip zero = suc zero
flip (suc zero) = zero

flip-flip : ∀ a → flip (flip a) ≡ a
flip-flip zero = refl
flip-flip (suc zero) = refl

inv : ∀ i a → just (flip i) ≡ just a → i ≡ flip a
inv zero (suc zero) refl = refl
inv (suc zero) zero refl = refl

fi : ∀ a → just (flip (flip a)) ≡ just a
fi a = cong just (flip-flip a)

-- [[1,1],[6,1]]: the sparse entry moves to row 1, column 0.
swapped : SFτ 1 1 (λ a b → M (flip a) (flip b))
swapped = select-Per flip flip (λ i → just (flip i)) (λ j → just (flip j)) fi fi inv inv ex-per

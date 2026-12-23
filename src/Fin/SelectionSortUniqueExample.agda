{-# OPTIONS --safe --without-K #-}
-- Weights (3, 1, 2) and their rotation by π a = a + 1 (mod 3) have the same sorted values 1, 2, 3.
module Fin.SelectionSortUniqueExample where

open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin; zero; suc; toℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Fin.SelectionSort
open import Fin.SelectionSortUnique

w : Fin 3 → ℕ
w zero = 3
w (suc zero) = 1
w (suc (suc zero)) = 2

π π⁻¹ : Fin 3 → Fin 3
π zero = suc zero
π (suc zero) = suc (suc zero)
π (suc (suc zero)) = zero
π⁻¹ zero = suc (suc zero)
π⁻¹ (suc zero) = zero
π⁻¹ (suc (suc zero)) = suc zero

same : ∀ j → e (sorting w) (toℕ j) ≡ e (sorting (λ a → w (π a))) (toℕ j)
same = sorted-values-unique w π π⁻¹ (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl })
  (λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl }) (sorting w) (sorting (λ a → w (π a)))

-- Both sort to 1, 2, 3 by computation.
rotated-values : e (sorting (λ a → w (π a))) 0 ≡ 1
rotated-values = refl

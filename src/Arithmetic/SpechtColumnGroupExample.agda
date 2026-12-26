{-# OPTIONS --safe --without-K #-}
-- Regression for `Arithmetic.SpechtColumnGroup.v-eq-sum` on the (2,2) rectangle (a = 2 rows, k = 2 columns):
-- the ε-column product and the column-group sum agree by `refl` on sample words of length 4,
-- for the identity tableau and for the tableau exchanging the entries 1 and 4.
module Arithmetic.SpechtColumnGroupExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Integer.Base as ZB using (ℤ; +_; -[1+_])
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Tensor.WordBasis using (Word; Perm; gram)
open import Tensor.WordActionCompose using (idₚ)
open import Arithmetic.SpechtVector using (v)
open import Arithmetic.SpechtColumnGroup using (colsum)
open import Tensor.WordPermutation using (inv)
open import Tensor.WordBasis using (act)

-- The transposition of the positions 0 and 3.
swap03 : Fin 4 → Fin 4
swap03 zero = suc (suc (suc zero))
swap03 (suc zero) = suc zero
swap03 (suc (suc zero)) = suc (suc zero)
swap03 (suc (suc (suc zero))) = zero

t₀₃ : Perm 4
t₀₃ = record { π = swap03 ; π⁻¹ = swap03
             ; π⁻¹π = λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl ; (suc (suc (suc zero))) → refl }
             ; ππ⁻¹ = λ { zero → refl ; (suc zero) → refl ; (suc (suc zero)) → refl ; (suc (suc (suc zero))) → refl } }

rhs : Perm 4 → Word 2 4 → ℤ
rhs t w = colsum 2 2 (λ y → gram w (act (inv t) y))

w₁ w₂ w₃ : Word 2 4
w₁ = zero ∷ suc zero ∷ zero ∷ suc zero ∷ []     -- the row word: v = +1
w₂ = zero ∷ suc zero ∷ suc zero ∷ zero ∷ []     -- v = -1
w₃ = zero ∷ zero ∷ suc zero ∷ zero ∷ []         -- repeated letter in a column: v = 0

id-w₁ : v 2 2 idₚ w₁ ≡ + 1
id-w₁ = refl
id-w₁′ : rhs idₚ w₁ ≡ + 1
id-w₁′ = refl
id-w₂ : v 2 2 idₚ w₂ ≡ rhs idₚ w₂
id-w₂ = refl
id-w₃ : v 2 2 idₚ w₃ ≡ rhs idₚ w₃
id-w₃ = refl
sw-w₁ : v 2 2 t₀₃ w₁ ≡ rhs t₀₃ w₁
sw-w₁ = refl
sw-w₂ : v 2 2 t₀₃ w₂ ≡ rhs t₀₃ w₂
sw-w₂ = refl
sw-w₃ : v 2 2 t₀₃ w₃ ≡ rhs t₀₃ w₃
sw-w₃ = refl

{-# OPTIONS --safe --without-K #-}
-- Regression checks of `Tensor.DeterminantTensor` for a = 2 and a = 3, by `refl` on integer matrices.
module Tensor.DeterminantTensorExample where

open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (_∷_; [])
open import Data.Integer.Base using (+_; -[1+_])
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Matrix.Determinant Z.+-*-commutativeRing using (det)
open import Matrix.Determinant.Sign Z.+-*-commutativeRing using (ε)
open import Tensor.WordBasis using (Word; inner)
open import Tensor.DeterminantTensor using (Δ; act-power)
open import Tensor.DeterminantTensorPower using (Δpow)

-- a = 2: g = (1 2; 3 4), det g = −2.
g₂ : Fin 2 → Fin 2 → _
g₂ zero zero = + 1
g₂ zero (suc zero) = + 2
g₂ (suc zero) zero = + 3
g₂ (suc zero) (suc zero) = + 4

det-g₂ : det g₂ ≡ -[1+ 1 ]
det-g₂ = refl

-- ‖Δ₂‖² = 2! and g^{⊗2} Δ₂ = det g · Δ₂ on each of the four words
norm₂ : inner (Δ 2) (Δ 2) ≡ + 2
norm₂ = refl

cov₂-00 : act-power g₂ (Δ 2) (zero ∷ zero ∷ []) ≡ + 0
cov₂-00 = refl
cov₂-01 : act-power g₂ (Δ 2) (zero ∷ suc zero ∷ []) ≡ -[1+ 1 ]
cov₂-01 = refl
cov₂-10 : act-power g₂ (Δ 2) (suc zero ∷ zero ∷ []) ≡ + 2
cov₂-10 = refl
cov₂-11 : act-power g₂ (Δ 2) (suc zero ∷ suc zero ∷ []) ≡ + 0
cov₂-11 = refl

-- a = 3: g = (2 0 1; 1 3 0; 0 1 1), det g = 2·3 + 1·1 = 7.
g₃ : Fin 3 → Fin 3 → _
g₃ zero zero = + 2
g₃ zero (suc zero) = + 0
g₃ zero (suc (suc zero)) = + 1
g₃ (suc zero) zero = + 1
g₃ (suc zero) (suc zero) = + 3
g₃ (suc zero) (suc (suc zero)) = + 0
g₃ (suc (suc zero)) zero = + 0
g₃ (suc (suc zero)) (suc zero) = + 1
g₃ (suc (suc zero)) (suc (suc zero)) = + 1

det-g₃ : det g₃ ≡ + 7
det-g₃ = refl

norm₃ : inner (Δ 3) (Δ 3) ≡ + 6
norm₃ = refl

-- g^{⊗3} Δ₃ at the words 012, 102 and 001 is 7, −7 and 0.
cov₃-012 : act-power g₃ (Δ 3) (zero ∷ suc zero ∷ suc (suc zero) ∷ []) ≡ + 7
cov₃-012 = refl
cov₃-102 : act-power g₃ (Δ 3) (suc zero ∷ zero ∷ suc (suc zero) ∷ []) ≡ -[1+ 6 ]
cov₃-102 = refl
cov₃-001 : act-power g₃ (Δ 3) (zero ∷ zero ∷ suc zero ∷ []) ≡ + 0
cov₃-001 = refl

-- Δ₂^{⊗2} on words of length 4: ‖·‖² = (2!)² = 4, and g₂^{⊗4} Δ₂^{⊗2} = (det g₂)² Δ₂^{⊗2} = 4 Δ₂^{⊗2} at 0101.
norm-pow₂ : inner (Δpow 2 2) (Δpow 2 2) ≡ + 4
norm-pow₂ = refl

cov-pow₂ : act-power g₂ (Δpow 2 2) (zero ∷ suc zero ∷ zero ∷ suc zero ∷ []) ≡ + 4
cov-pow₂ = refl

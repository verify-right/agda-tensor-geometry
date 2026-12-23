{-# OPTIONS --safe --without-K #-}
-- Cleared orthogonality over 𝔽₃ (`Tensor.AnalyticBiasCharacter`), computed by `refl`.
-- F(x) = x₁ + 2x₂ and G(y) = y₁ + y₂ on 𝔽₃³ (one-leg tensors with coefficients (0,1,2) and (0,1,1)) give 27·27 = 729 pairs
-- of which Z = 243 satisfy F x + G y = 0. The convolution side Σ_a (D_{aF} ⊛ D_{aG})(c) is
-- 729 + 2·243 = 1215 for c = 0 (a = 0 contributes all 729 pairs) and 2·243 = 486 for c = 1; the theorem gives
-- 1215 + 243 = 729 + 3·243 and 486 + 243 = 729.
module Tensor.AnalyticBiasCharacterExample where

open import Data.Nat.Base using (ℕ; _+_; _*_)
open import Data.Fin.Base using (Fin; toℕ)
open import Data.Fin.Properties using (_≟_)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Relation.Nullary.Decidable using (toWitness)
open import Data.Nat.Primality using (Prime; prime?)
import Data.Nat.Properties as NP
open import Algebra.Properties.CommutativeMonoid.Sum NP.+-0-commutativeMonoid using (sum)
open import Counting.Finite using (count)
open import Counting.CountProduct using (finite-×)
import Arithmetic.FinPrimeField 1 (toWitness {a? = prime? 3} _) as F3
open F3 using (_⊕_; _⊗_; 𝟘; 𝟙; inverse; isCommutativeRing; reduce)
open import Tensor.AnalyticBias isCommutativeRing using (points; evalT; Vecs)
open import Tensor.AnalyticBiasSum isCommutativeRing using (sub)
open import Tensor.AnalyticBiasCharacter isCommutativeRing inverse
open import Tensor.Index using (Index)

T₁ T₂ : Index (3 ∷ []) → Fin 3
T₁ (i , tt) = reduce (toℕ i)
T₂ (i , tt) = reduce (toℕ i * toℕ i)

F G : Vecs (3 ∷ []) → Fin 3
F = evalT T₁
G = evalT T₂

EA = points (3 ∷ [])

Z : ℕ
Z = count (finite-× EA EA) (λ { (x , y) → (F x ⊕ G y) ≟ 𝟘 })

Z-value : Z ≡ 243
Z-value = refl

conv : Fin 3 → ℕ
conv c = sum {3} (λ a → sum {3} (λ k → count EA (λ x → (a ⊗ F x) ≟ k) * count EA (λ y → (a ⊗ G y) ≟ sub c k)))

conv-0 : conv 𝟘 ≡ 1215
conv-0 = refl

conv-1 : conv 𝟙 ≡ 486
conv-1 = refl

-- The theorem at c = 0 and c = 1.
cleared-0 : conv 𝟘 + Z ≡ 729 + 3 * 243
cleared-0 = trans (cleared-bias-⊞ EA EA F G 𝟘) refl

cleared-1 : conv 𝟙 + Z ≡ 729
cleared-1 = trans (cleared-bias-⊞ EA EA F G 𝟙) refl

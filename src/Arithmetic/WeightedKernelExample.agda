{-# OPTIONS --safe --without-K #-}
-- Regression example: column weights σ = [0,0,3], row weights τ = [0,2,2,2], x = 1/2 (scaled: ω t = 2^(3−t)).
-- Column mass 17/8 = 17/8·8, row mass 14/8 = 7/4. The cutoff is t = 0 (one row, two columns), even though
-- globally there are fewer columns than rows. The search returns the least cutoff.
--     M = [1 1 1; 0 0 1; 0 0 2; 0 0 3],   kernel vector (1, −1, 0).
module Arithmetic.WeightedKernelExample where

open import Data.Nat.Base as ℕ using (ℕ; zero; suc; _≤_; _<_; s≤s; z≤n)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Integer.Base as ℤ using (ℤ; +_; -[1+_])
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_,_; proj₁; proj₂; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Matrix.Base (CommutativeRing.semiring ZP.+-*-commutativeRing) using (Matrix; sum)
open import Arithmetic.DeterminantBudget using (sumN)
open import Arithmetic.WeightedCutoff using (geometric; geometric-anti; count; module Weighted)
open import Arithmetic.WeightedKernel

σ : Fin 3 → ℕ
σ zero = 0
σ (suc zero) = 0
σ (suc (suc zero)) = 3

τ : Fin 4 → ℕ
τ zero = 0
τ (suc zero) = 2
τ (suc (suc zero)) = 2
τ (suc (suc (suc zero))) = 2

M : Matrix 4 3
M zero zero = + 1
M zero (suc zero) = + 1
M zero (suc (suc zero)) = + 1
M (suc zero) zero = + 0
M (suc zero) (suc zero) = + 0
M (suc zero) (suc (suc zero)) = + 1
M (suc (suc zero)) zero = + 0
M (suc (suc zero)) (suc zero) = + 0
M (suc (suc zero)) (suc (suc zero)) = + 2
M (suc (suc (suc zero))) zero = + 0
M (suc (suc (suc zero))) (suc zero) = + 0
M (suc (suc (suc zero))) (suc (suc zero)) = + 3

ω : ℕ → ℕ
ω = geometric 1 2 3

mass : (sumN (λ c → ω (τ c)) ≡ 14) × (sumN (λ a → ω (σ a)) ≡ 17)
mass = refl , refl

-- counts at the cutoff t = 0: one row, two columns.
cutoff-counts : (count τ 0 ≡ 1) × (count σ 0 ≡ 2)
cutoff-counts = refl , refl

-- (1, −1, 0) is a kernel vector of M.
v : Fin 3 → ℤ
v zero = + 1
v (suc zero) = -[1+ 0 ]
v (suc (suc zero)) = + 0

v-kernel : ∀ c → sum (λ a → M c a ℤ.* v a) ≡ + 0
v-kernel zero = refl
v-kernel (suc zero) = refl
v-kernel (suc (suc zero)) = refl
v-kernel (suc (suc (suc zero))) = refl

open import Data.Fin.Properties using (all?)
open import Relation.Nullary.Decidable using (from-yes; _→-dec_)
open import Relation.Nullary using (¬?)
import Data.Integer.Properties as ZP′
open import Data.Nat.Properties using (_≤?_; _<?_)

support : ∀ c a → M c a ≢ + 0 → τ c ≤ σ a
support = from-yes (all? λ c → all? λ a → ¬? (M c a ZP′.≟ + 0) →-dec (τ c ≤? σ a))

σ≤3 : ∀ a → σ a ≤ 3
σ≤3 = from-yes (all? λ a → σ a ≤? 3)

τ≤3 : ∀ c → τ c ≤ 3
τ≤3 = from-yes (all? λ c → τ c ≤? 3)

result = weighted-kernel M σ τ support ω 3 (geometric-anti 1 2 3 (s≤s z≤n)) σ≤3 τ≤3 (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))))))))))))

-- The search returns the cutoff t = 0.
cutoff-0 : proj₁ result ≡ 0
cutoff-0 = refl

-- The vector produced by the extractor (Smith form of the restricted 1×2 matrix [1 1]): (−1, 1, 0), a primitive
-- kernel vector, up to sign the vector (1, −1, 0) above.
extracted : Fin 3 → ℤ
extracted = Kernel.vector (proj₂ (proj₂ (proj₂ result)))

extracted-values : (extracted zero ≡ -[1+ 0 ]) × (extracted (suc zero) ≡ + 1) × (extracted (suc (suc zero)) ≡ + 0)
extracted-values = refl , refl , refl

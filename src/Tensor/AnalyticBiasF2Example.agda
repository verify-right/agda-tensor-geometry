{-# OPTIONS --safe --without-K #-}
-- Direct sums over 𝔽₂.
-- P(x) = x₁ + x₂ on 𝔽₂² is balanced (Z₀ = Z₁ = 2, signed bias 0); Q(z,x) = z₁x₁ on 𝔽₂² × 𝔽₂³ has
-- Z₀ = 24, Z₁ = 8 of 32 points (signed bias 16). P(x) + Q(z,x') has Z₀ = Z₁ = 64 of 128 points:
-- the signed bias 0·16 = 0, and 2·64 − 128 = (2·2 − 4)(2·24 − 32) = 0·16.
module Tensor.AnalyticBiasF2Example where

open import Data.Nat.Base using (_*_)
open import Data.Integer.Base using (+_; _-_)
open import Data.List.Base using (_∷_; [])
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
import Data.Integer.Base
import Data.Integer.Properties as ZP
import Algebra.Properties.CommutativeMonoid.Sum ZP.+-0-commutativeMonoid as ZS
open import Counting.Finite using (to)
open import Freyd.F2 using (F; o; i; _⊗_; isField)
open import Tensor.Index using (Index)
open import Tensor.AnalyticBias isField using (N; evalT; points)
open import Tensor.AnalyticBiasExample using (rank1; diag)
open import Tensor.AnalyticBiasSum isField
open import Tensor.AnalyticBiasF2

P : Index (2 ∷ []) → F
P = rank1 Data.Fin.Base.zero
  where import Data.Fin.Base

Q : Index (2 ∷ 3 ∷ []) → F
Q = diag Data.Fin.Base.zero
  where import Data.Fin.Base

dist-P : Dist P o ≡ 2
dist-P = refl

dist-Q : Dist Q o ≡ 24
dist-Q = refl

sbias-Q : sbias Q ≡ + 16
sbias-Q = refl

zero-pairs : ZeroSum P Q ≡ 64
zero-pairs = refl

-- The theorem on this instance.
product-of-biases : (+ ZeroSum P Q) - (+ OneSum P Q) ≡ sbias P Data.Integer.Base.* sbias Q
product-of-biases = bias-⊞ P Q
  where import Data.Integer.Base

cleared : (+ (2 * ZeroSum P Q)) - (+ (N (2 ∷ []) * N (2 ∷ 3 ∷ []))) ≡ ((+ (2 * Dist P o)) - (+ N (2 ∷ []))) Data.Integer.Base.* ((+ (2 * Dist Q o)) - (+ N (2 ∷ 3 ∷ [])))
cleared = bias-⊞-cleared P Q
  where import Data.Integer.Base

-- Character sum Σ_x ψ(Q x) over the 32 points equals the signed count.
character-Q : ZS.sum {N (2 ∷ 3 ∷ [])} (λ k → ψ (evalT Q (to (points (2 ∷ 3 ∷ [])) k))) ≡ + 16
character-Q = trans (character-sum Q) sbias-Q

-- Orthogonality of ψ.
orthogonality-1 : ψ (i ⊗ o) Data.Integer.Base.+ ψ (i ⊗ i) ≡ + 0
orthogonality-1 = refl

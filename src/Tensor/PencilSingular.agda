{-# OPTIONS --safe --without-K #-}
-- Singular 2 × 2 pencils.  With E = E₀₀, det(xE + yB) = y(B₁₁x + (B₀₀B₁₁ − B₀₁B₁₀)y); it vanishes
-- identically exactly when B₁₁ = 0 and B₀₁B₁₀ = 0.  Under these conditions the tensor has exact
-- rank at most 2, by two general facts about tensors of shape 2 × 2 × 2:
--   * if T(i,j,1) = 0 for all i j (support in one index of the last leg), then
--     T = Σ_m T(·,m,0) ⊗ e_m ⊗ e₀;
--   * if T(i,1,k) = 0 for all i k (support in one index of the middle leg), then
--     T = Σ_m T(·,0,m) ⊗ e₀ ⊗ e_m.
-- B₀₁ = B₁₁ = 0 gives the first case, B₁₀ = B₁₁ = 0 the second; the zero pair is covered by either.
-- No field is needed.  Only `B₀₁B₁₀ = 0 → B₀₁ = 0 ⊎ B₁₀ = 0` uses the absence of zero divisors.
open import Algebra.Bundles using (CommutativeSemiring)
module Tensor.PencilSingular {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R hiding (zero)
open import Tensor.Finite R using (Tensor; sum; sum-cong-≋)
open import Matrix.Base semiring using (Matrix; I; delta-left)
open import Tensor.PencilExact R using (pencil; shape; term)
import Tensor.Decomposition R as E
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Algebra.Properties.CommutativeSemigroup *-commutativeSemigroup using (x∙yz≈y∙xz)

-- The matrix unit E₀₀ and the first basis vector.
E₀₀ : Matrix 2 2
E₀₀ zero zero = 1#
E₀₀ _ _ = 0#

e₀ : Fin 2 → Carrier
e₀ zero = 1#
e₀ (suc zero) = 0#

-- Support in the index 0 of the last leg.
last-leg-supported : (T : Tensor shape) → (∀ i j → T (i , j , suc zero , tt) ≈ 0#) → E.Exact T 2
last-leg-supported T z = E.exact
  (λ m → (λ i → T (i , m , zero , tt)) E.∷ ((λ j → I j m) E.∷ (e₀ E.∷ E.[])))
  λ { (i , j , k , tt) → trans (sum-cong-≋ {2} (λ m → term (T (i , m , zero , tt)) (I j m) (e₀ k)))
    (trans (delta-left j (λ m → T (i , m , zero , tt) * e₀ k)) (fin i j k)) }
  where
  fin : ∀ i j k → T (i , j , zero , tt) * e₀ k ≈ T (i , j , k , tt)
  fin i j zero = *-identityʳ _
  fin i j (suc zero) = trans (zeroʳ _) (sym (z i j))

-- Support in the index 0 of the middle leg.
middle-leg-supported : (T : Tensor shape) → (∀ i k → T (i , suc zero , k , tt) ≈ 0#) → E.Exact T 2
middle-leg-supported T z = E.exact
  (λ m → (λ i → T (i , zero , m , tt)) E.∷ (e₀ E.∷ ((λ k → I k m) E.∷ E.[])))
  λ { (i , j , k , tt) → trans (sum-cong-≋ {2} (λ m → rearr (T (i , zero , m , tt)) (e₀ j) (I k m)))
    (trans (delta-left k (λ m → T (i , zero , m , tt) * e₀ j)) (fin i j k)) }
  where
  rearr : ∀ a b c → a * (b * (c * 1#)) ≈ c * (a * b)
  rearr a b c = trans (*-cong refl (trans (*-cong refl (*-identityʳ c)) (*-comm b c)))
    (trans (sym (*-assoc a c b)) (trans (*-cong (*-comm a c) refl) (*-assoc c a b)))
  fin : ∀ i j k → T (i , zero , k , tt) * e₀ j ≈ T (i , j , k , tt)
  fin i zero k = *-identityʳ _
  fin i (suc zero) k = trans (zeroʳ _) (sym (z i k))

-- Pencil (E₀₀, B) with B₁₁ = 0 and B₀₁ = 0, or with B₁₁ = 0 and B₁₀ = 0.
singular-column : (B : Matrix 2 2) → B zero (suc zero) ≈ 0# → B (suc zero) (suc zero) ≈ 0# →
  E.Exact (pencil E₀₀ B) 2
singular-column B b01 b11 = last-leg-supported (pencil E₀₀ B)
  λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → b01 ; (suc zero) (suc zero) → b11 }

singular-row : (B : Matrix 2 2) → B (suc zero) zero ≈ 0# → B (suc zero) (suc zero) ≈ 0# →
  E.Exact (pencil E₀₀ B) 2
singular-row B b10 b11 = middle-leg-supported (pencil E₀₀ B)
  λ { zero zero → refl ; zero (suc zero) → refl ; (suc zero) zero → b10 ; (suc zero) (suc zero) → b11 }

-- With no zero divisors, B₁₁ = 0 and B₀₁B₁₀ = 0 give a two-term decomposition.
singular-exact : (∀ x y → x * y ≈ 0# → x ≈ 0# ⊎ y ≈ 0#) → (B : Matrix 2 2) →
  B (suc zero) (suc zero) ≈ 0# → B zero (suc zero) * B (suc zero) zero ≈ 0# →
  E.Exact (pencil E₀₀ B) 2
singular-exact nzd B b11 prod with nzd _ _ prod
... | inj₁ b01 = singular-column B b01 b11
... | inj₂ b10 = singular-row B b10 b11

-- The zero pair.
zero-pair-exact : E.Exact (pencil (λ _ _ → 0#) (λ _ _ → 0#)) 2
zero-pair-exact = last-leg-supported _ λ { zero _ → refl ; (suc zero) _ → refl }

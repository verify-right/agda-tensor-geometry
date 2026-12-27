{-# OPTIONS --safe --without-K #-}
-- `Arithmetic.PairwiseFill.tall-rank` with the exact scalar hypothesis.
--
-- Let n = #{i | rᵢ ≠ 0} = Σ (supp rᵢ) (n ≤ d₃, and n ≤ Σ rᵢ since rᵢ ≥ 1 on the support). `tall-rank-exact` needs only
-- n + 1 distinct scalars (`Scalars d₂ n`) instead of d₃ + 1: T ≳ E₁₃(n).
open import Algebra.Bundles using (CommutativeRing)
open import Level using (0ℓ)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)

module Arithmetic.PairwiseFillExact {ℓ} (R : CommutativeRing 0ℓ ℓ)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open import Data.Nat.Base using (ℕ)
import Data.Nat.Properties as ℕP
open import Data.List.Base using ([]; _∷_)
import Relation.Binary.PropositionalEquality as ≡
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)
open import Tensor.Finite K.commutativeSemiring using (Tensor)
open import Tensor.Restriction K.commutativeSemiring using (Restricts)
open import Arithmetic.PairwiseWitness K.commutativeSemiring using (E₁₃)
open import Arithmetic.PairwiseCount using (supp)
open import Arithmetic.PairwiseFill R _≟_ inv
  using (Scalars; rk; Enumeration; enumerate; tall-ctx; active-sep)

-- T ≳ E₁₃(#{i | rᵢ ≠ 0}) from #{i | rᵢ ≠ 0} + 1 distinct scalars.
tall-rank-exact : ∀ {d₁ d₂ d₃} (T : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₂ (Σℕ (supp (rk T))) →
                  Restricts T (E₁₃ (Σℕ (supp (rk T))))
tall-rank-exact {d₂ = d₂} {d₃ = d₃} T sc = ≡.subst (λ m → Restricts T (E₁₃ m)) count
  (tall-ctx T σ inc (λ k → active-sep T (σ k) (active k)) (≡.subst (Scalars d₂) (≡.sym count) sc))
  where open Enumeration (enumerate d₃ (rk T))

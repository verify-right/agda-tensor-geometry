{-# OPTIONS --safe --without-K #-}
-- Growth bounds for the three single-leg cuts of a three-leg tensor, with the exact scalar hypothesis.
--
-- `k3-growth-exact` is `Tensor.PairwiseGrowth.k3-growth` (cut {0} | {1,2}) with `Arithmetic.PairwiseFillExact.tall-rank-exact`:
-- n + 1 distinct scalars, n = #{i | rᵢ ≠ 0}.
-- The cuts {1} | {0,2} and {0,1} | {2} apply it to the tensors `swap₀₁ t`, `rot t` with the cut leg first. A leg permutation
-- is not a restriction (restrictions act legwise), so the passage back to t needs a hypothesis on the spectrum:
-- `F (permuted t) ≤ F t`, which holds when F is invariant under permuting legs. That invariance is not part of `Spectrum`.
open import Algebra.Bundles using (CommutativeRing)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.Definitions using (Decidable)
open import Relation.Nullary.Negation using (¬_)
open import Data.Product.Base using (Σ)
module Tensor.PairwiseGrowthCuts (R : CommutativeRing lzero lzero)
  (let module K = CommutativeRing R)
  (_≟_ : Decidable K._≈_)
  (inv : ∀ {x} → ¬ (x K.≈ K.0#) → Σ K.Carrier λ y → x K.* y K.≈ K.1#) where

open import Data.Nat.Base as ℕ using (_≤_; _^_; _*_)
import Data.Nat.Properties as ℕP
open import Data.Vec.Base as V using ()
open import Data.Product.Base using (_,_; ∃; _×_; proj₂)
open import Data.List.Base using ([]; _∷_)
open import Data.Unit.Base using (tt)
open import Algebra.Properties.CommutativeMonoid.Sum ℕP.+-0-commutativeMonoid using () renaming (sum to Σℕ)
open import Arithmetic.PairwiseCount using (supp; pairwise-bound)
open import Tensor.Finite K.commutativeSemiring using (Tensor)
open import Tensor.RestrictionAlgebraConcrete K.commutativeSemiring using (tensorAlgebra)
open import Tensor.RestrictionSpectrum using (OrderedMonoid; Spectrum)
open import Tensor.EPRGrowth using (EPRFamily)
open import Tensor.EPRConcrete K.commutativeSemiring using (eprFamily)
open import Tensor.EPRConcrete13 K.commutativeSemiring using (eprFamily13)
open import Arithmetic.PairwiseFill R _≟_ inv using (Scalars; rk; wide-rank)
open import Arithmetic.PairwiseFillExact R _≟_ inv using (tall-rank-exact)
open import Tensor.PairwiseGrowth R _≟_ inv using (max-wide; zero-wide; assemble)

-- Legs brought to the front.
swap₀₁ : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → Tensor (d₂ ∷ d₁ ∷ d₃ ∷ [])
swap₀₁ t (j , i , k , tt) = t (i , j , k , tt)

rot : ∀ {d₁ d₂ d₃} → Tensor (d₁ ∷ d₂ ∷ d₃ ∷ []) → Tensor (d₃ ∷ d₁ ∷ d₂ ∷ [])
rot t (k , i , j , tt) = t (i , j , k , tt)

module _ {M : OrderedMonoid} (S : Spectrum (tensorAlgebra 2) M) where
  open OrderedMonoid M
  open Spectrum S

  -- Cut {0} | {1,2}, n + 1 scalars with n = #{i | rᵢ ≠ 0}.
  k3-growth-exact : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₂ (Σℕ (supp (rk t))) → ∀ {θ} a →
                    θ ≤ᵥ F (EPRFamily.E (eprFamily 1) 2) → θ ≤ᵥ F (EPRFamily.E eprFamily13 2) →
                    2 ^ (a * 2) ≤ Σℕ (rk t) → θ ^ᵥ a ≤ᵥ F ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t)
  k3-growth-exact {d₁} {d₂} {d₃} t sc {θ} a h₁₂ h₁₃ floor = use (max-wide t (zero-wide t) d₃ (rk t) (wide-rank t))
    where
      use : (∃ λ m → (∀ i → rk t i ≤ m) × _) → _
      use (m , le , r₁₂) = assemble S ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t) {R = Σℕ (rk t)} {θ = θ} {a = a} r₁₂ (tall-rank-exact t sc)
        (pairwise-bound record { wide = le ; tall = ℕP.≤-refl }) h₁₂ h₁₃ floor

  -- Cut {1} | {0,2}.
  k3-growth-cut₁ : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₁ (Σℕ (supp (rk (swap₀₁ t)))) → ∀ {θ} a →
                   θ ≤ᵥ F (EPRFamily.E (eprFamily 1) 2) → θ ≤ᵥ F (EPRFamily.E eprFamily13 2) →
                   F ((d₂ V.∷ d₁ V.∷ d₃ V.∷ V.[]) , swap₀₁ t) ≤ᵥ F ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t) →
                   2 ^ (a * 2) ≤ Σℕ (rk (swap₀₁ t)) → θ ^ᵥ a ≤ᵥ F ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t)
  k3-growth-cut₁ t sc a h₁₂ h₁₃ sym floor = ≤-trans (k3-growth-exact (swap₀₁ t) sc a h₁₂ h₁₃ floor) sym

  -- Cut {2} | {0,1}.
  k3-growth-cut₂ : ∀ {d₁ d₂ d₃} (t : Tensor (d₁ ∷ d₂ ∷ d₃ ∷ [])) → Scalars d₁ (Σℕ (supp (rk (rot t)))) → ∀ {θ} a →
                   θ ≤ᵥ F (EPRFamily.E (eprFamily 1) 2) → θ ≤ᵥ F (EPRFamily.E eprFamily13 2) →
                   F ((d₃ V.∷ d₁ V.∷ d₂ V.∷ V.[]) , rot t) ≤ᵥ F ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t) →
                   2 ^ (a * 2) ≤ Σℕ (rk (rot t)) → θ ^ᵥ a ≤ᵥ F ((d₁ V.∷ d₂ V.∷ d₃ V.∷ V.[]) , t)
  k3-growth-cut₂ t sc a h₁₂ h₁₃ sym floor = ≤-trans (k3-growth-exact (rot t) sc a h₁₂ h₁₃ floor) sym

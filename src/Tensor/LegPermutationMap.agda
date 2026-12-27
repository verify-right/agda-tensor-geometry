{-# OPTIONS --safe --without-K #-}
-- The leg permutations swap₀₁ and rot as maps of the restriction algebra of three-leg tensors.
--
-- Both preserve restriction (`Tensor.LegPermutation`) and commute entry by entry with the Kronecker
-- product and the unit tensor.  So `pullback swapᴬ F` and `pullback rotᴬ F` are spectra for every
-- spectrum F.  For the symmetric spectra of `Tensor.SymmetricSpectrum` these have the values of F.
open import Algebra.Bundles using (CommutativeSemiring)
open import Level using () renaming (zero to lzero)
module Tensor.LegPermutationMap (R : CommutativeSemiring lzero lzero) where

open CommutativeSemiring R using (refl)
open import Data.Fin.Base using (zero)
open import Data.Product.Base using (_×_; _,_)
open import Data.Vec.Base using ([]; _∷_)
open import Tensor.Finite R using (Tensor; _≈ᵗ_)
open import Tensor.LegPermutation R using (swap₀₁; rot; restricts-swap; restricts-rot)
open import Tensor.Restriction R using (Restricts; restricts-refl; restricts-congʳ; restricts-congˡ)
open import Tensor.RestrictionAlgebraConcrete R using (tensorAlgebra; Obj)
open import Tensor.SpectrumComposition using (AlgebraMap)

private
  equal : ∀ {ds} {S T : Tensor ds} → S ≈ᵗ T → Restricts T S × Restricts S T
  equal {S = S} e = restricts-congˡ e (restricts-refl S) , restricts-congʳ e (restricts-refl S)

  swapᴼ rotᴼ : Obj 3 → Obj 3
  swapᴼ (a ∷ b ∷ c ∷ [] , t) = b ∷ a ∷ c ∷ [] , swap₀₁ t
  rotᴼ  (a ∷ b ∷ c ∷ [] , t) = c ∷ a ∷ b ∷ [] , rot t

swapᴬ : AlgebraMap (tensorAlgebra 2) (tensorAlgebra 2)
swapᴬ = record
  { φ      = swapᴼ
  ; φ-mono = λ { {_ ∷ _ ∷ _ ∷ [] , _} {_ ∷ _ ∷ _ ∷ [] , _} r → restricts-swap r }
  ; φ-⊠    = record
    { φ-ε = equal (λ { (zero , zero , zero , _) → refl })
    ; φ-∙ = λ { (_ ∷ _ ∷ _ ∷ [] , _) (_ ∷ _ ∷ _ ∷ [] , _) → equal (λ _ → refl) }
    }
  }

rotᴬ : AlgebraMap (tensorAlgebra 2) (tensorAlgebra 2)
rotᴬ = record
  { φ      = rotᴼ
  ; φ-mono = λ { {_ ∷ _ ∷ _ ∷ [] , _} {_ ∷ _ ∷ _ ∷ [] , _} r → restricts-rot r }
  ; φ-⊠    = record
    { φ-ε = equal (λ { (zero , zero , zero , _) → refl })
    ; φ-∙ = λ { (_ ∷ _ ∷ _ ∷ [] , _) (_ ∷ _ ∷ _ ∷ [] , _) → equal (λ _ → refl) }
    }
  }

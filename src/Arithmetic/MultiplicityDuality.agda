{-# OPTIONS --safe --without-K #-}
-- Linear functionals built from jets: F P = Σ_ρ w ρ · J_ρ P with each J_ρ a linear functional (e.g. a Taylor coefficient)
-- is `Polynomial.DualFunctional.Linear`.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.MultiplicityDuality {c ℓ} (R : CommutativeRing c ℓ) where

open import Polynomial.ListRing R using (Poly; _≈ₚ_)
open import Polynomial.MonicBasisExpansion R using (lincomb)
open import Polynomial.DualFunctional R using (Linear)
open import Polynomial.BoundedSum R using (sumN; sumN-cong; sumN-scale)
open import Finite.BoundedSumFin R using (sumN-fin)
open import Finite.SumRing R using (sum-swap; sum-scale; sum-cong; sum-add)
import Level
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Fin.Base using (Fin; toℕ)
open CommutativeRing R using (Carrier; _*_; _≈_; refl; sym; trans; semiring)
  renaming (*-cong to *ᴿ-cong)
open import Matrix.Base semiring using (sum)

record JetFamily (n : ℕ) : Set (c Level.⊔ ℓ) where
  field
    J : Fin n → Poly → Carrier
    J-cong : ∀ ρ {P Q} → P ≈ₚ Q → J ρ P ≈ J ρ Q
    J-lin : ∀ ρ m (co : ℕ → Carrier) (b : ℕ → Poly) → J ρ (lincomb m co b) ≈ sumN m (λ j → co j * J ρ (b j))

weighted : ∀ {n} (F : JetFamily n) (w : Fin n → Carrier) → Linear (λ P → sum (λ ρ → w ρ * JetFamily.J F ρ P))
weighted {n} F w = record { cong = λ e → sum-cong (λ ρ → *ᴿ-cong refl (J-cong ρ e)) ; lin = lin′ }
  where
  open JetFamily F
  lin′ : ∀ m co b → sum (λ ρ → w ρ * J ρ (lincomb m co b)) ≈ sumN m (λ j → co j * sum (λ ρ → w ρ * J ρ (b j)))
  lin′ m co b = trans (sum-cong {n} step₁) (trans (sum-swap (λ ρ (j : Fin m) → w ρ * (co (toℕ j) * J ρ (b (toℕ j)))))
    (trans (sum-cong {m} step₂) (sym (sumN-fin m (λ j → co j * sum (λ ρ → w ρ * J ρ (b j)))))))
    where
    step₁ : ∀ ρ → w ρ * J ρ (lincomb m co b) ≈ sum (λ (j : Fin m) → w ρ * (co (toℕ j) * J ρ (b (toℕ j))))
    step₁ ρ = trans (*ᴿ-cong refl (trans (J-lin ρ m co b) (sumN-fin m (λ j → co j * J ρ (b j))))) (sum-scale (w ρ) (λ (j : Fin m) → co (toℕ j) * J ρ (b (toℕ j))))
    step₂ : ∀ (j : Fin m) → sum (λ ρ → w ρ * (co (toℕ j) * J ρ (b (toℕ j)))) ≈ co (toℕ j) * sum (λ ρ → w ρ * J ρ (b (toℕ j)))
    step₂ j = trans (sum-cong {n} (λ ρ → trans (sym (CommutativeRing.*-assoc R _ _ _)) (trans (*ᴿ-cong (CommutativeRing.*-comm R _ _) refl) (CommutativeRing.*-assoc R _ _ _))))
      (sym (sum-scale (co (toℕ j)) (λ ρ → w ρ * J ρ (b (toℕ j)))))

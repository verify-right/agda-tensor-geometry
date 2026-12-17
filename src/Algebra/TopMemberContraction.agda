{-# OPTIONS --safe --without-K #-}
-- An explicit contracting homotopy when one member contains the ambient group (report Cor 2.3).
--
-- If X ⊆ A₀, the complex is the cone of the identity (`Algebra.DeletionComplex` splits off index 0), and
--   (h f)(0 ∪ V) = f(V),   (h f)(V) = 0      (0 ∉ V)
-- satisfies `homotopy`: ∂(h f) ∙ h(∂ f) = f, `h²`: h(h f) = 0, and `h-in`: h preserves arrangement chains.
-- No signs and no hypothesis on the ring of coefficients.
open import Algebra.Bundles using (AbelianGroup)
module Algebra.TopMemberContraction {c ℓ} (G : AbelianGroup c ℓ) where

open AbelianGroup G renaming (Carrier to A)
open import Algebra.Properties.Group group using (ε⁻¹≈ε)
open import Algebra.DeletionComplex G
open import Algebra.DistributiveAcyclic G using (In)
open import Algebra.ConeTransfer G using (Chain-in)
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Vec.Base using (_∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Level using (Level)

h : ∀ {n} → Chain (suc n) → Chain (suc n)
h f (true ∷ V) = f (false ∷ V)
h f (false ∷ V) = ε

private
  ∂ε : ∀ {n} V → ∂ {n} (λ _ → ε) V ≈ ε
  ∂ε V = ∂-zero V

homotopy : ∀ {n} (f : Chain (suc n)) → ∀ U → ∂ (h f) U ∙ h (∂ f) U ≈ f U
homotopy f (false ∷ V) = trans (∙-congʳ (trans (∙-congˡ (∂ε V)) (identityʳ _))) (identityʳ _)
homotopy f (true ∷ V) =
  trans (sym (assoc _ _ _)) (trans (∙-congʳ (comm _ _)) (trans (assoc _ _ _) (trans (∙-congˡ (inverseˡ _)) (identityʳ _))))

h² : ∀ {n} (f : Chain (suc n)) → ∀ U → h (h f) U ≈ ε
h² f (true ∷ V) = refl
h² f (false ∷ V) = refl

h-in : ∀ {p n} (X : Subgroup p) (As : Fin (suc n) → Subgroup p) → (∀ {x} → member X x → member (As zero) x) →
  ∀ f → Chain-in X As f → Chain-in X As (h f)
h-in X As X⊆A₀ f m (true ∷ V) =
  proj₁ (m (false ∷ V)) , λ { zero _ → X⊆A₀ (proj₁ (m (false ∷ V))) ; (suc i) e → proj₂ (m (false ∷ V)) (suc i) e }
h-in X As X⊆A₀ f m (false ∷ V) = ε-closed X , λ i _ → ε-closed (As i)

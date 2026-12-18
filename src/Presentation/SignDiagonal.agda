{-# OPTIONS --safe --without-K #-}
-- σ is diagonal, and a sum over subsets with one possibly nonzero term picks it.
--   σ(A, A′) = 0 unless A = A′ (`σ-off`);  Σ_{A′} f(A′) = f(A) when f(A′) = 0 for A′ ≠ A (`sumV-pick`).
open import Algebra.Bundles using (CommutativeRing)
module Presentation.SignDiagonal {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (true; false)
open import Data.Vec.Base using (_∷_; [])
open import Relation.Binary.PropositionalEquality as ≡ using (_≡_; _≢_)
open import Presentation.DeletionMatrix R using (Subset; sumV; sumV-cong; sumV-0)
open import Presentation.ProductSubsets R using (σ)
open import Algebra.Properties.Ring (CommutativeRing.ring R) using (-0#≈0#)

σ-off : ∀ {k} (A A′ : Subset k) → A ≢ A′ → σ A A′ ≈ 0#
σ-off [] [] ne with ne ≡.refl
... | ()
σ-off (false ∷ A) (false ∷ A′) ne = σ-off A A′ (λ e → ne (≡.cong (false ∷_) e))
σ-off (false ∷ A) (true ∷ A′) ne = refl
σ-off (true ∷ A) (false ∷ A′) ne = refl
σ-off (true ∷ A) (true ∷ A′) ne = trans (neg-cong (σ-off A A′ (λ e → ne (≡.cong (true ∷_) e)))) -0#≈0#
  where neg-cong = CommutativeRing.-‿cong R

sumV-pick : ∀ {k} (f : Subset k → Carrier) (A : Subset k) → (∀ A′ → A′ ≢ A → f A′ ≈ 0#) → sumV f ≈ f A
sumV-pick {zero} f [] z = refl
sumV-pick {suc k} f (false ∷ A) z = trans (+-cong (sumV-pick (λ W → f (false ∷ W)) A (λ W ne → z (false ∷ W) (λ e → ne (tail e)))) rest) (+-identityʳ _)
  where
  tail : ∀ {x y : Subset k} → (false ∷ x) ≡ (false ∷ y) → x ≡ y
  tail ≡.refl = ≡.refl
  rest = trans (sumV-cong (λ W → z (true ∷ W) (λ ()))) (sumV-0 {k})
sumV-pick {suc k} f (true ∷ A) z = trans (+-cong rest (sumV-pick (λ W → f (true ∷ W)) A (λ W ne → z (true ∷ W) (λ e → ne (tail e))))) (+-identityˡ _)
  where
  tail : ∀ {x y : Subset k} → (true ∷ x) ≡ (true ∷ y) → x ≡ y
  tail ≡.refl = ≡.refl
  rest = trans (sumV-cong (λ W → z (false ∷ W) (λ ()))) (sumV-0 {k})

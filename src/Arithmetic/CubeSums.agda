{-# OPTIONS --safe --without-K #-}
-- Linearity and Fubini for sums over the Boolean cube with rational values.
module Arithmetic.CubeSums where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as QP
open import Data.Rational.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Presentation.DeletionMatrix QP.+-*-commutativeRing public using (sumV; sumV-cong; sumV-0; δ; δ-apply; δ-applyʳ)

private
  r₁ : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
  r₁ = solve-∀
  r₂ : ∀ k a b → k * a + k * b ≡ k * (a + b)
  r₂ = solve-∀

sumV-add : ∀ m (f g : Vec Bool m → ℚ) → sumV (λ x → f x + g x) ≡ sumV f + sumV g
sumV-add zero    f g = refl
sumV-add (suc m) f g =
  trans (cong₂ _+_ (sumV-add m (λ x → f (false ∷ x)) (λ x → g (false ∷ x)))
                   (sumV-add m (λ x → f (true ∷ x)) (λ x → g (true ∷ x))))
        (r₁ (sumV (λ x → f (false ∷ x))) (sumV (λ x → g (false ∷ x))) (sumV (λ x → f (true ∷ x))) (sumV (λ x → g (true ∷ x))))

sumV-scale : ∀ m (k : ℚ) (f : Vec Bool m → ℚ) → sumV (λ x → k * f x) ≡ k * sumV f
sumV-scale zero    k f = refl
sumV-scale (suc m) k f =
  trans (cong₂ _+_ (sumV-scale m k (λ x → f (false ∷ x))) (sumV-scale m k (λ x → f (true ∷ x))))
        (r₂ k (sumV (λ x → f (false ∷ x))) (sumV (λ x → f (true ∷ x))))

sumV-swap : ∀ m k (h : Vec Bool m → Vec Bool k → ℚ) →
            sumV (λ x → sumV (λ y → h x y)) ≡ sumV (λ y → sumV (λ x → h x y))
sumV-swap zero    k h = refl
sumV-swap (suc m) k h =
  trans (cong₂ _+_ (sumV-swap m k (λ x y → h (false ∷ x) y)) (sumV-swap m k (λ x y → h (true ∷ x) y)))
        (sym (sumV-add k (λ y → sumV (λ x → h (false ∷ x) y)) (λ y → sumV (λ x → h (true ∷ x) y))))

-- Monotonicity.
sumV-mono : ∀ m {f g : Vec Bool m → ℚ} → (∀ x → f x Q.≤ g x) → sumV f Q.≤ sumV g
sumV-mono zero    h = h []
sumV-mono (suc m) h = QP.+-mono-≤ (sumV-mono m (λ x → h (false ∷ x))) (sumV-mono m (λ x → h (true ∷ x)))

sumV-scaleʳ : ∀ m (k : ℚ) (f : Vec Bool m → ℚ) → sumV (λ x → f x * k) ≡ sumV f * k
sumV-scaleʳ m k f = trans (sumV-cong {m} (λ x → QP.*-comm (f x) k)) (trans (sumV-scale m k f) (QP.*-comm k (sumV f)))

sumV-pos : ∀ m {f : Vec Bool m → ℚ} → (∀ x → 0ℚ Q.< f x) → 0ℚ Q.< sumV f
sumV-pos zero    h = h []
sumV-pos (suc m) h = QP.<-≤-trans (QP.≤-<-trans (QP.≤-reflexive refl) (QP.+-mono-< (sumV-pos m (λ x → h (false ∷ x))) (sumV-pos m (λ x → h (true ∷ x))))) QP.≤-refl

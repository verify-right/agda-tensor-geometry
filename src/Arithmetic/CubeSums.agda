{-# OPTIONS --safe --without-K #-}
-- Linearity and Fubini for sums over the Boolean cube with rational values.
module Arithmetic.CubeSums where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Vec.Base using (Vec; []; _∷_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Rational.Base as Q using (ℚ; 0ℚ; 1ℚ; _+_; _*_)
import Data.Rational.Properties as QP
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Algebra.WordSum using (related)
open import Algebra.Bundles using (CommutativeRing)
open import Presentation.DeletionMatrix QP.+-*-commutativeRing public using (sumV; sumV-cong; sumV-0; δ; δ-apply; δ-applyʳ)
open import Presentation.DeletionMatrix QP.+-*-commutativeRing using (module SumV; sumV-isWordSum)

sumV-add : ∀ m (f g : Vec Bool m → ℚ) → sumV (λ x → f x + g x) ≡ sumV f + sumV g
sumV-add = SumV.∙-homo

sumV-scale : ∀ m (k : ℚ) (f : Vec Bool m → ℚ) → sumV (λ x → k * f x) ≡ k * sumV f
sumV-scale m k f = sym (SumV.linear (k *_) (cong (k *_)) (QP.*-distribˡ-+ k) m f)

sumV-swap : ∀ m k (h : Vec Bool m → Vec Bool k → ℚ) →
            sumV (λ x → sumV (λ y → h x y)) ≡ sumV (λ y → sumV (λ x → h x y))
sumV-swap m k h = sym (SumV.exchange sumV (sumV-cong {k}) (λ _ F → sumV-add k (F false) (F true)) m h)

-- Monotonicity.
private S = CommutativeRing.setoid QP.+-*-commutativeRing

sumV-mono : ∀ m {f g : Vec Bool m → ℚ} → (∀ x → f x Q.≤ g x) → sumV f Q.≤ sumV g
sumV-mono m = related S S sumV-isWordSum sumV-isWordSum Q._≤_ (λ { refl refl h → h })
  (λ _ h → QP.+-mono-≤ (h false) (h true)) m

sumV-scaleʳ : ∀ m (k : ℚ) (f : Vec Bool m → ℚ) → sumV (λ x → f x * k) ≡ sumV f * k
sumV-scaleʳ m k f = trans (sumV-cong {m} (λ x → QP.*-comm (f x) k)) (trans (sumV-scale m k f) (QP.*-comm k (sumV f)))

sumV-pos : ∀ m {f : Vec Bool m → ℚ} → (∀ x → 0ℚ Q.< f x) → 0ℚ Q.< sumV f
sumV-pos m = SumV.closed (0ℚ Q.<_) (λ { refl h → h }) (λ _ h → QP.+-mono-< (h false) (h true)) m

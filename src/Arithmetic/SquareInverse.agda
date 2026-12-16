{-# OPTIONS --safe --without-K #-}
-- A right inverse of an injective square matrix is a two-sided inverse, over any commutative semiring.
-- J is injective when J x = J y implies x = y for coefficient vectors x, y. If J·N = I then
-- J·(N·J) = (J·N)·J = J = J·I, so the columns of N·J and I have equal images and injectivity gives N·J = I.
-- No determinant is used. Instances: `Arithmetic.VandermondeInverse` (injectivity from
-- `Polynomial.UnitNodeVanishing`) and the Hermite jet matrix (`Polynomial.JetVanishing`).
open import Algebra.Bundles using (CommutativeSemiring)
module Arithmetic.SquareInverse {c ℓ} (R : CommutativeSemiring c ℓ) where

open CommutativeSemiring R
open import Level using (_⊔_)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Matrix.Base semiring using (Matrix; _·_; I; sum; _≋_; ·-assoc; ·-cong; ·-identityˡ; ·-identityʳ)

-- J x = J y ⇒ x = y.
Injective : ∀ {n} → Matrix n n → Set (c ⊔ ℓ)
Injective {n} J = ∀ (x y : Fin n → Carrier) → (∀ i → sum (λ k → J i k * x k) ≈ sum (λ k → J i k * y k)) → ∀ k → x k ≈ y k

right⇒left : ∀ {n} (J N : Matrix n n) → J · N ≋ I → Injective J → N · J ≋ I
right⇒left J N JN inj k l = inj (λ k′ → (N · J) k′ l) (λ k′ → I k′ l) same k
  where
  J·NJ : J · (N · J) ≋ J
  J·NJ i j = trans (sym (·-assoc J N J i j)) (trans (·-cong {A = J · N} {A′ = I} {B = J} {B′ = J} JN (λ _ _ → refl) i j) (·-identityˡ J i j))
  same : ∀ i → sum (λ k′ → J i k′ * (N · J) k′ l) ≈ sum (λ k′ → J i k′ * I k′ l)
  same i = trans (J·NJ i l) (sym (·-identityʳ J i l))

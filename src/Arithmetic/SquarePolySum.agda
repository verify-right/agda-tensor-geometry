{-# OPTIONS --safe --without-K #-}
-- Left multiplication distributes over a finite sum of polynomials,
-- and over a sum of such sums.
--
-- The lists are the polynomials of Polynomial.ListRing, which needs
-- a commutative ring. Lang, Algebra, GTM 211, Chapter IV, §1.
open import Algebra.Bundles using (CommutativeRing)
module Arithmetic.SquarePolySum {c ℓ} (R : CommutativeRing c ℓ) where

open import Data.Fin.Base using (Fin) renaming (zero to fzero; suc to fsuc)
open import Data.Nat.Base using (zero; suc)
open import Polynomial.ListRing R
  using (Poly; _*ₚ_; _≈ₚ_; ≈-refl; ≈-trans; +-cong; *-distribˡ; *-zeroʳ)
open import Arithmetic.CoefficientSum R using (psum)

psum-cong : ∀ {n} {f g : Fin n → Poly} → (∀ k → f k ≈ₚ g k) → psum f ≈ₚ psum g
psum-cong {zero} _ = ≈-refl
psum-cong {suc n} e = +-cong (e fzero) (psum-cong (λ k → e (fsuc k)))

psum-mul : ∀ {n} V (f : Fin n → Poly) → V *ₚ psum f ≈ₚ psum (λ k → V *ₚ f k)
psum-mul {zero} V _ = *-zeroʳ V
psum-mul {suc n} V f =
  ≈-trans (*-distribˡ V (f fzero) (psum (λ k → f (fsuc k))))
          (+-cong ≈-refl (psum-mul V (λ k → f (fsuc k))))

psum-mul₂ : ∀ {m n} V (f : Fin m → Fin n → Poly) →
  V *ₚ psum (λ i → psum (f i)) ≈ₚ psum (λ i → psum (λ j → V *ₚ f i j))
psum-mul₂ V f =
  ≈-trans (psum-mul V (λ i → psum (f i)))
          (psum-cong (λ i → psum-mul V (f i)))

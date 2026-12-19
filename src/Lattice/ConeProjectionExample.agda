{-# OPTIONS --safe --without-K #-}
-- Projecting (1, 3) onto the half-space cone C = { y : y₁ ≤ y₀ } of ℤ².
--
-- The candidate is p = (2, 2). Its certificate is one inequality: for y ∈ C,
--     ⟪ x − p , y − p ⟫ = y₁ − y₀ ≤ 0.
-- `Lattice.ConeProjection` then gives minimality, uniqueness, and the cone identity ⟪ x − p , p ⟫ = 0, which here reads
-- (−1)·2 + 1·2 = 0. The squared distance is 2, so p is the closest point of the cone, and there is no closer integer
-- point of C.
module Lattice.ConeProjectionExample where

open import Data.Nat.Base as ℕ using (ℕ; _<_)
open import Data.Integer.Base as ℤ using (ℤ; +_; _-_; _≤_; 0ℤ)
import Data.Integer.Properties as ZP
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality as PE using (_≡_; refl)
open import Lattice.ConeProjection

C : Vec → Set
C y = y 1 ≤ y 0

zeroC : C (λ _ → 0ℤ)
zeroC = ZP.≤-refl

doubleC : ∀ y → C y → C (λ i → y i ℤ.+ y i)
doubleC y c = ZP.+-mono-≤ c c

x p : Vec
x 0 = + 1
x _ = + 3
p _ = + 2

-- The certificate: one inequality per point of the cone.
cert : VI 2 C x p
cert y c = ZP.≤-trans (ZP.≤-reflexive (value (y 0) (y 1))) (ZP.i≤j⇒i-j≤0 c)
  where value : ∀ a b → ((0ℤ ℤ.+ (+ 1 - + 2) ℤ.* (a - + 2)) ℤ.+ (+ 3 - + 2) ℤ.* (b - + 2)) ≡ b - a
        value = solve-∀

-- The squared distance, by evaluation.
distance : ‖_‖² 2 (x ⊖ p) ≡ + 2
distance = refl

-- p is a closest point of C, it is the only certified one, and the residual is orthogonal to it.
closest : ∀ y → C y → ‖_‖² 2 (x ⊖ p) ≤ ‖_‖² 2 (x ⊖ y)
closest = vi⇒closest 2 C x p cert

orthogonal : ⟪_,_⟫ 2 (x ⊖ p) p ≡ 0ℤ
orthogonal = cone-orthogonal 2 C zeroC doubleC x p ZP.≤-refl cert

only : ∀ q → C q → VI 2 C x q → ∀ i → i ℕ.< 2 → p i ≡ q i
only q cq vq = vi-unique 2 C x p q ZP.≤-refl cq cert vq

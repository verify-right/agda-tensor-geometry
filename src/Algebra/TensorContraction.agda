{-# OPTIONS --safe --without-K #-}
-- Tensor products of normalized contractions (matrix form), toward Künneth.
--
-- First factor: a × a matrices d₁, h₁ and a grading involution σ (σ² = 1, σ d₁ = − d₁ σ, σ h₁ = − h₁ σ);
-- second factor: b × b matrices d₂, h₂. With e₁ = 1 − d₁h₁ − h₁d₁ the total data on (a·b) × (a·b) are
--   d = d₁ ⊗ 1 + σ ⊗ d₂,   h = h₁ ⊗ 1 + e₁σ ⊗ h₂.
-- `d²`: d d = 0. (Remaining: h² = 0, h d h = h, 1 − dh − hd = e₁ ⊗ e₂; see the handoff for the computation.)
open import Algebra.Bundles using (CommutativeRing; Ring)
open import Data.Nat.Base using (ℕ)
module Algebra.TensorContraction {c ℓ} (R : CommutativeRing c ℓ) (a b : ℕ) where

open CommutativeRing R using (0#; 1#) renaming (Carrier to C)
open import Data.Nat.Base using (_*_)
open import Matrix.Base (CommutativeRing.semiring R) using (Matrix; _·_; _≋_; I; ≋-trans; ≋-sym; ≋-refl; ·-identityˡ; ·-identityʳ)
open import Matrix.Kronecker (CommutativeRing.commutativeSemiring R) using (_⊗_; mixed-product; ⊗-cong)
open import Matrix.KroneckerRing R using (_⊞_; ⊗-+ˡ; ⊗-0ˡ; ⊗-0ʳ)
import Matrix.SquareRing as SR
import Algebra.NoncommutativeSolver as NS
open import Data.Fin.Base using (Fin) renaming (zero to f0; suc to fs)

private
  module Big = Ring (SR.Mat R (a * b))

module _ (d₁ σ : Matrix a a) (d₂ : Matrix b b)
         (d₁d₁ : (d₁ · d₁) ≋ (λ _ _ → 0#)) (d₂d₂ : (d₂ · d₂) ≋ (λ _ _ → 0#))
         (σσ : (σ · σ) ≋ I) (σd₁ : (σ · d₁) ⊞ (d₁ · σ) ≋ (λ _ _ → 0#)) where

  d : Matrix (a * b) (a * b)
  d = (d₁ ⊗ I) ⊞ (σ ⊗ d₂)

  private
    A B : Matrix (a * b) (a * b)
    A = d₁ ⊗ I
    B = σ ⊗ d₂
    ρ : Fin 2 → Matrix (a * b) (a * b)
    ρ f0 = A
    ρ (fs _) = B
    open NS (SR.Mat R (a * b)) using (var; _⊕_; solve) renaming (_⊗_ to _⊛_)

  d² : (d · d) ≋ (λ _ _ → 0#)
  d² = ≋-trans (solve ρ ((var f0 ⊕ var (fs f0)) ⊛ (var f0 ⊕ var (fs f0)))
                        (((var f0 ⊛ var f0) ⊕ (var f0 ⊛ var (fs f0))) ⊕ ((var (fs f0) ⊛ var f0) ⊕ (var (fs f0) ⊛ var (fs f0)))) _)
       (λ i j → R.trans (R.+-cong (R.trans (R.+-cong (AA i j) refl) (R.+-identityˡ _)) (R.trans (R.+-cong refl (BB i j)) (R.+-identityʳ _)))
                (R.trans (R.+-cong (AB i j) (BA i j)) (R.trans (R.sym (⊗-+ˡ (d₁ · σ) (σ · d₁) d₂ i j))
                  (R.trans (⊗-cong {A = (d₁ · σ) ⊞ (σ · d₁)} {A′ = λ _ _ → 0#} {B = d₂} {B′ = d₂} (λ i′ j′ → R.trans (R.+-comm _ _) (σd₁ i′ j′)) ≋-refl i j)
                           (⊗-0ˡ {m = a} {n = a} d₂ i j)))))
    where
    module R = CommutativeRing R
    refl = R.refl
    AA : (A · A) ≋ (λ _ _ → 0#)
    AA = ≋-trans {a * b} {a * b} (mixed-product d₁ I d₁ I) (≋-trans {a * b} {a * b} (⊗-cong {a} {a} {b} {b} {d₁ · d₁} {λ _ _ → 0#} {I · I} {I · I} d₁d₁ ≋-refl) (⊗-0ˡ {m = a} {n = a} (I · I)))
    BB : (B · B) ≋ (λ _ _ → 0#)
    BB = ≋-trans {a * b} {a * b} (mixed-product σ d₂ σ d₂) (≋-trans {a * b} {a * b} (⊗-cong {a} {a} {b} {b} {σ · σ} {σ · σ} {d₂ · d₂} {λ _ _ → 0#} ≋-refl d₂d₂) (⊗-0ʳ {p = b} {q = b} (σ · σ)))
    AB : (A · B) ≋ ((d₁ · σ) ⊗ d₂)
    AB = ≋-trans {a * b} {a * b} (mixed-product d₁ I σ d₂) (⊗-cong {a} {a} {b} {b} {d₁ · σ} {d₁ · σ} {I · d₂} {d₂} ≋-refl (·-identityˡ d₂))
    BA : (B · A) ≋ ((σ · d₁) ⊗ d₂)
    BA = ≋-trans {a * b} {a * b} (mixed-product σ d₂ d₁ I) (⊗-cong {a} {a} {b} {b} {σ · d₁} {σ · d₁} {d₂ · I} {d₂} ≋-refl (·-identityʳ d₂))

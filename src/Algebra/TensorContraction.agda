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

-- First-factor identities in the ring of a × a matrices.
module FirstFactor (d₁ h₁ σ : Matrix a a)
    (d₁d₁ : (d₁ · d₁) ≋ (λ _ _ → 0#))
    (σd₁ : (σ · d₁) ⊞ (d₁ · σ) ≋ (λ _ _ → 0#)) (σh₁ : (σ · h₁) ⊞ (h₁ · σ) ≋ (λ _ _ → 0#)) where
  private
    module Ma = Ring (SR.Mat R a)
    open NS (SR.Mat R a) using (var; 𝟏; _⊕_; ⊝_; solve) renaming (_⊗_ to _⊛_)
    ρ : Fin 3 → Matrix a a
    ρ f0 = d₁
    ρ (fs f0) = h₁
    ρ (fs (fs _)) = σ
    D H S : NS.Expr (SR.Mat R a) 3
    D = var f0
    H = var (fs f0)
    S = var (fs (fs f0))
    E : NS.Expr (SR.Mat R a) 3
    E = (𝟏 ⊕ (⊝ (D ⊛ H))) ⊕ (⊝ (H ⊛ D))
    open import Algebra.Properties.Group Ma.+-group using (x∙y⁻¹≈ε⇒x≈y)
    open import Algebra.Properties.Ring (SR.Mat R a) using (-0#≈0#)
    z : ∀ {x y : Matrix a a} → x Ma.≈ Ma.0# → Ma._*_ x y Ma.≈ Ma.0#
    z {y = y} e = Ma.trans (Ma.*-congʳ e) (Ma.zeroˡ y)
    z′ : ∀ {x y : Matrix a a} → x Ma.≈ Ma.0# → Ma._*_ y x Ma.≈ Ma.0#
    z′ {y = y} e = Ma.trans (Ma.*-congˡ e) (Ma.zeroʳ y)
    s0 : ∀ {x y : Matrix a a} → x Ma.≈ Ma.0# → y Ma.≈ Ma.0# → Ma._+_ x y Ma.≈ Ma.0#
    s0 e f = Ma.trans (Ma.+-cong e f) (Ma.+-identityʳ Ma.0#)
    n0 : ∀ {x : Matrix a a} → x Ma.≈ Ma.0# → Ma.-_ x Ma.≈ Ma.0#
    n0 e = Ma.trans (Ma.-‿cong e) -0#≈0#

  e₁ : Matrix a a
  e₁ = Ma._-_ (Ma._-_ Ma.1# (d₁ · h₁)) (h₁ · d₁)

  -- d₁ e₁ = e₁ d₁ (d₁e₁ − e₁d₁ = −d₁d₁h₁ + h₁d₁d₁).
  d-e : (d₁ · e₁) ≋ (e₁ · d₁)
  d-e = x∙y⁻¹≈ε⇒x≈y _ _ (Ma.trans (solve ρ ((D ⊛ E) ⊕ (⊝ (E ⊛ D))) ((⊝ ((D ⊛ D) ⊛ H)) ⊕ (H ⊛ (D ⊛ D))) _)
    (s0 (n0 (z d₁d₁)) (z′ d₁d₁)))

  -- σ e₁ = e₁ σ (σe₁ − e₁σ = −Ph₁ + d₁Q − Qd₁ + h₁P, P = σd₁ + d₁σ, Q = σh₁ + h₁σ).
  σ-e : (σ · e₁) ≋ (e₁ · σ)
  σ-e = x∙y⁻¹≈ε⇒x≈y _ _ (Ma.trans (solve ρ ((S ⊛ E) ⊕ (⊝ (E ⊛ S)))
          ((((⊝ (((S ⊛ D) ⊕ (D ⊛ S)) ⊛ H)) ⊕ (D ⊛ ((S ⊛ H) ⊕ (H ⊛ S)))) ⊕ (⊝ (((S ⊛ H) ⊕ (H ⊛ S)) ⊛ D))) ⊕ (H ⊛ ((S ⊛ D) ⊕ (D ⊛ S)))) _)
    (s0 (s0 (s0 (n0 (z σd₁)) (z′ σh₁)) (n0 (z σh₁))) (z′ σd₁)))

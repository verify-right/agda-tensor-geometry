{-# OPTIONS --safe --without-K #-}
-- Presentation change used in the horseshoe argument for cokernel length.
-- For C : b × n and A : a × n the matrix [I C; 0 A] : (b+a) × (b+n) presents the same module as A,
-- with b redundant generators. It is column-equivalent to the block-diagonal bd I A through
-- the unitriangular matrix [I -C; 0 I]:
--     [I C; 0 A] · [I -C; 0 I] = [I 0; 0 A].
-- Reference: R. Horn and C. Johnson, Matrix Analysis, 2nd ed., §0.7.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.LengthPresentationChange {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R using (Carrier; _≈_; _+_; _*_; 0#; 1#; -_; semiring; refl; sym; trans; +-cong; +-identityˡ; +-identityʳ; -‿inverseˡ; -‿inverseʳ; zeroʳ; *-identityʳ)
open import Data.Nat.Base as ℕ using (ℕ)
open import Matrix.Base semiring using (Matrix; sum-cong-≋; sum-zero; _·_; _≋_; ≋-refl; ≋-sym; ≋-trans; ·-identityˡ; ·-identityʳ; ·-cong; I)
open import Matrix.BlockCat semiring
open import Matrix.BlockDiagonal R using (bd; bd-I)
open import Matrix.BlockTriangularDeterminant R using (ut)
open import Freyd.Presentation semiring using (_⊞_; ⊞-cong)
open import Freyd.RingBridge R using (zero-·)
open import Matrix.Equivalence R using (Equivalent; Invertible; inverse; left; right)

private
  Zm : ∀ {m n} → Matrix m n
  Zm _ _ = 0#

  neg : ∀ {m n} → Matrix m n → Matrix m n
  neg C i j = - C i j

  zr : ∀ {m k n} (X : Matrix m k) → (X · Zm {k} {n}) ≋ Zm
  zr {k = k} X i j = trans (sum-cong-≋ {k} (λ l → zeroʳ _)) (sum-zero k)

  ⊞-Zl : ∀ {m n} (X : Matrix m n) → (Zm ⊞ X) ≋ X
  ⊞-Zl X i j = +-identityˡ _

  ⊞-Zr : ∀ {m n} (X : Matrix m n) → (X ⊞ Zm) ≋ X
  ⊞-Zr X i j = +-identityʳ _

-- [I C; 0 A]
presentation-with-generators : ∀ {a b n} → Matrix b n → Matrix a n → Matrix (b ℕ.+ a) (b ℕ.+ n)
presentation-with-generators {a} {b} {n} C A = vcat (hcat (I {b}) C) (hcat (Zm {a} {b}) A)

-- (I + C) multiplication: [I C; 0 A] · [I C′; 0 I] = [I C′+C; 0 A].
product-ut : ∀ {a b n} (C C′ : Matrix b n) (A : Matrix a n) →
  (presentation-with-generators C A · ut I C′ I) ≋
    vcat (hcat (I {b}) (C′ ⊞ C)) (hcat (Zm {a} {b}) A)
product-ut {a} {b} {n} C C′ A = ≋-trans (vcat-· (hcat I C) (hcat Zm A) (ut I C′ I)) (vcat-cong top bottom)
  where
  V₁ = hcat (I {b}) C′
  V₂ = hcat (Zm {n} {b}) (I {n})
  top : (hcat (I {b}) C · ut I C′ I) ≋ hcat (I {b}) (C′ ⊞ C)
  top = ≋-trans (hcat-vcat I C V₁ V₂)
    (≋-trans (⊞-cong {A = I · V₁} {A′ = hcat I C′} {B = C · V₂} {B′ = hcat Zm C}
        (≋-trans (·-hcat I I C′) (hcat-cong (·-identityˡ I) (·-identityˡ C′)))
        (≋-trans (·-hcat C Zm I) (hcat-cong (zr C) (·-identityʳ C))))
      (≋-trans (hcat-⊞ I Zm C′ C) (hcat-cong (⊞-Zr I) ≋-refl)))
  bottom : (hcat (Zm {a} {b}) A · ut I C′ I) ≋ hcat (Zm {a} {b}) A
  bottom = ≋-trans (hcat-vcat Zm A V₁ V₂)
    (≋-trans (⊞-cong {A = Zm · V₁} {A′ = Zm} {B = A · V₂} {B′ = hcat Zm A}
        (zero-· V₁) (≋-trans (·-hcat A Zm I) (hcat-cong (zr A) (·-identityʳ A))))
      (≋-trans (⊞-Zl _) ≋-refl))

-- bd I A for a rectangular A; it agrees with `bd` when A is square.
diag : ∀ {a b n} → Matrix a n → Matrix (b ℕ.+ a) (b ℕ.+ n)
diag {a} {b} {n} A = vcat (hcat (I {b}) (Zm {b} {n})) (hcat (Zm {a} {b}) A)

-- C′ ⊞ C = 0 collapses the product to diag A.
column-clear : ∀ {a b n} (C C′ : Matrix b n) (A : Matrix a n) → (C′ ⊞ C) ≋ Zm →
  (presentation-with-generators C A · ut I C′ I) ≋ diag {b = b} A
column-clear C C′ A z = ≋-trans (product-ut C C′ A) (vcat-cong (hcat-cong ≋-refl z) ≋-refl)

-- [I C; 0 I] is invertible with inverse [I -C; 0 I].
ut-invertible : ∀ {b n} (C : Matrix b n) → Invertible (ut I C I)
ut-invertible {b} {n} C = record
  { inverse = ut I (neg C) I
  ; left = ≋-trans (column-clear {a = n} {b = b} (neg C) C I (λ i j → -‿inverseʳ _)) (bd-I {b} {n})
  ; right = ≋-trans (column-clear {a = n} {b = b} C (neg C) I (λ i j → -‿inverseˡ _)) (bd-I {b} {n})
  }

-- The presentation with generators is equivalent to bd I A.
generators-equivalent : ∀ {a b n} (C : Matrix b n) (A : Matrix a n) →
  Equivalent (presentation-with-generators C A) (diag {b = b} A)
generators-equivalent {a} {b} {n} C A = record
  { left-factor = I
  ; right-factor = ut I (neg C) I
  ; left-invertible = record { inverse = I {b ℕ.+ a} ; left = ·-identityˡ (I {b ℕ.+ a}) ; right = ·-identityˡ (I {b ℕ.+ a}) }
  ; right-invertible = ut-invertible (neg C)
  ; certificate = ≋-trans (·-cong (·-identityˡ (presentation-with-generators C A)) (≋-refl {A = ut I (neg C) I})) (column-clear C (neg C) A (λ i j → -‿inverseˡ _))
  }

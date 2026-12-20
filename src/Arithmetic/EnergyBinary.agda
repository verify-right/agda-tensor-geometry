{-# OPTIONS --safe --without-K #-}
-- For an integer matrix whose entries are all 0 or 1, energy (the sum
-- of squared entries) equals the plain sum of entries, since 0² = 0
-- and 1² = 1. The all-ones m×n matrix is the sharpest instance: its
-- energy is m·n, the number of entries, including the empty shapes
-- m = 0 and n = 0 where it is 0.
--
-- `energy` is not redefined here. It is `Matrix.Frobenius.energy`
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Frobenius.agda),
-- `energy A = tr (A · A ᵀ) = Σ_i Σ_j (A i j)²`, instantiated at the
-- commutative semiring of the integers exactly as `Arithmetic.EnergyScale`
-- and `Integer.TwoError`
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/TwoError.agda)
-- already do.
module Arithmetic.EnergyBinary where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Fin.Base using (Fin)
open import Data.Integer.Base using (ℤ; _*_; _+_; +_; 1ℤ)
import Data.Integer.Properties as Z
import Data.Nat.Base as ℕ
open import Data.Nat.Base using (ℕ) renaming (_*_ to _*ℕ_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)

-- The integers' commutative semiring, as used by Integer.TwoError and
-- Arithmetic.EnergyScale.
private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Base (CommutativeSemiring.semiring R)
  using (Matrix; sum; sum-cong-≋)
open import Matrix.Frobenius R using (energy)
open ≡-Reasoning

-- A matrix whose every entry is 0 or 1. We state this directly as a
-- disjunction rather than introducing a dedicated Boolean-matrix type:
-- no such convention already exists among `Matrix.Base`, the sibling
-- arithmetic modules, or `Integer.TwoError`, and the disjunction is the
-- weakest hypothesis that lets `square-binary` below go through, per
-- entry, with no extra structure.
Binary : ∀ {m n} → Matrix m n → Set
Binary A = ∀ i j → A i j ≡ + 0 ⊎ A i j ≡ 1ℤ

-- The plain sum of all entries of a matrix.
entrySum : ∀ {m n} → Matrix m n → ℤ
entrySum A = sum (λ i → sum (λ j → A i j))

-- 0² = 0 and 1² = 1: a binary entry squares to itself.
square-binary : ∀ {x} → x ≡ + 0 ⊎ x ≡ 1ℤ → x * x ≡ x
square-binary (inj₁ refl) = Z.*-zeroˡ (+ 0)
square-binary (inj₂ refl) = Z.*-identityʳ 1ℤ

-- energy A = Σᵢⱼ (A i j)² = Σᵢⱼ A i j = entrySum A, when every entry is
-- 0 or 1.
energy-binary : ∀ {m n} (A : Matrix m n) → Binary A → energy A ≡ entrySum A
energy-binary {m} {n} A bin = begin
  energy A
    ≡⟨⟩
  sum {m} (λ i → sum {n} (λ j → A i j * A i j))
    ≡⟨ sum-cong-≋ {m} (λ i → sum-cong-≋ {n} (λ j → square-binary (bin i j))) ⟩
  sum {m} (λ i → sum {n} (λ j → A i j))
    ≡⟨⟩
  entrySum A
    ∎

-- The all-ones m×n matrix.
ones : ∀ m n → Matrix m n
ones m n i j = 1ℤ

ones-binary : ∀ m n → Binary (ones m n)
ones-binary m n i j = inj₂ refl

-- Summing n copies of 1ℤ gives the integer n.
sum-ones : ∀ n → sum {n} (λ (_ : Fin n) → 1ℤ) ≡ + n
sum-ones ℕ.zero = refl
sum-ones (ℕ.suc n) = begin
  1ℤ + sum {n} (λ _ → 1ℤ)  ≡⟨ cong (λ x → 1ℤ + x) (sum-ones n) ⟩
  1ℤ + (+ n)               ≡⟨ sym (Z.pos-+ 1 n) ⟩
  + ℕ.suc n                ∎

-- Summing m copies of the integer n gives m·n.
sum-const-pos : ∀ m n → sum {m} (λ (_ : Fin m) → + n) ≡ + (m *ℕ n)
sum-const-pos ℕ.zero n = refl
sum-const-pos (ℕ.suc m) n = begin
  + n + sum {m} (λ _ → + n)   ≡⟨ cong (λ x → + n + x) (sum-const-pos m n) ⟩
  + n + + (m *ℕ n)            ≡⟨ sym (Z.pos-+ n (m *ℕ n)) ⟩
  + (n ℕ.+ m *ℕ n)            ∎

-- energy of the all-ones m×n matrix is m·n, the number of its entries.
-- This includes the empty shapes m = 0 and n = 0, where energy is 0.
energy-ones : ∀ m n → energy (ones m n) ≡ + (m *ℕ n)
energy-ones m n = begin
  energy (ones m n)
    ≡⟨ energy-binary (ones m n) (ones-binary m n) ⟩
  sum {m} (λ i → sum {n} (λ j → 1ℤ))
    ≡⟨ sum-cong-≋ {m} (λ i → sum-ones n) ⟩
  sum {m} (λ (_ : Fin m) → + n)
    ≡⟨ sum-const-pos m n ⟩
  + (m *ℕ n)
    ∎

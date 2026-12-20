{-# OPTIONS --safe --without-K #-}
-- The all-ones a×b matrix tensored with the r×r identity is the
-- "shared block" pattern: b·r columns, split into b blocks of r
-- columns each, repeated identically across all a rows. Its energy
-- is a·b·r, the number of its (nonzero) entries, and the energy of
-- its k-th Kronecker power is (a·b·r)^k.
--
-- Both facts are direct compositions of lemmas already proved for the
-- two factors: `energy-ones` (`Arithmetic.EnergyBinary`, energy of the
-- all-ones matrix) and `energy-⊗-identity` (`Arithmetic.EnergyIdentity`,
-- energy of a matrix tensored with an identity), then `energy-power`
-- (energy of a Kronecker power) from `Matrix.Frobenius`
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Frobenius.agda),
-- instantiated at the integers exactly as in `Arithmetic.EnergyIdentity`.
-- `power`, the k-th Kronecker power (`power 0 A = [1]`,
-- `power (suc k) A = A ⊗ power k A`), is from `Matrix.Kronecker`
-- (same revision).
module Arithmetic.SharedBlockEnergy where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Integer.Base using (ℤ; _*_; +_)
import Data.Integer.Properties as Z
open import Data.Nat.Base using (ℕ) renaming (_*_ to _*ℕ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; trans)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Algebra.Properties.Semiring.Exp (CommutativeSemiring.semiring R) using (_^_)
open import Matrix.Kronecker R using (Matrix; I; _⊗_; power)
open import Matrix.Frobenius R using (energy; energy-power)
open import Arithmetic.EnergyBinary using (ones; energy-ones)
open import Arithmetic.EnergyIdentity using (energy-⊗-identity)
open ≡-Reasoning

-- + (a·b) · + r ≡ + (a·b·r), by the ring homomorphism `+_ : ℕ → ℤ`.
pos-*-assoc : ∀ a b r → + (a *ℕ b) * + r ≡ + (a *ℕ b *ℕ r)
pos-*-assoc a b r = sym (Z.pos-* (a *ℕ b) r)

-- The shared a×b block of ones, repeated identically over r
-- channels: energy (ones a b ⊗ Iᵣ) = a·b·r, the number of its
-- nonzero (unit) entries.
energy-ones-⊗-identity : ∀ a b r → energy (ones a b ⊗ I {r}) ≡ + (a *ℕ b *ℕ r)
energy-ones-⊗-identity a b r = begin
  energy (ones a b ⊗ I {r})
    ≡⟨ energy-⊗-identity (ones a b) r ⟩
  energy (ones a b) * + r
    ≡⟨ cong (_* + r) (energy-ones a b) ⟩
  + (a *ℕ b) * + r
    ≡⟨ pos-*-assoc a b r ⟩
  + (a *ℕ b *ℕ r)
    ∎

-- The k-th Kronecker power of the shared block has energy (a·b·r)^k,
-- by `energy-power` specialized along `energy-ones-⊗-identity`.
energy-ones-⊗-identity-power : ∀ a b r k →
  energy (power k (ones a b ⊗ I {r})) ≡ (+ (a *ℕ b *ℕ r)) ^ k
energy-ones-⊗-identity-power a b r k = begin
  energy (power k (ones a b ⊗ I {r}))
    ≡⟨ energy-power (ones a b ⊗ I {r}) k ⟩
  (energy (ones a b ⊗ I {r})) ^ k
    ≡⟨ cong (_^ k) (energy-ones-⊗-identity a b r) ⟩
  (+ (a *ℕ b *ℕ r)) ^ k
    ∎

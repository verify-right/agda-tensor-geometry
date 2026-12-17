{-# OPTIONS --safe --without-K #-}
-- The action of a Kronecker product on a vector, coordinatewise.
--
-- For A : m × n, B : p × r and v on Fin (n · r), indexed by pairs (a, b) via `combine`:
--   ((A ⊗ B) v)(i, k) = Σₐ A i a · Σ_b B k b · v(a, b)   (`kron-apply`).
-- With A = π₁, B = π₂ this reads ((π₁ ⊗ π₂) v)(i, k) = (π₁ (ψ h̄))ᵢ for the matrix ψ(a, b) = v(a, b) and h̄ = row k of π₂.
open import Algebra.Bundles using (CommutativeRing)
module Algebra.KroneckerApply {c ℓ} (R : CommutativeRing c ℓ) where

open CommutativeRing R
open import Data.Nat.Base using (ℕ) renaming (_*_ to _×ℕ_)
open import Data.Fin.Base using (Fin; combine)
import Relation.Binary.PropositionalEquality as P
open import Matrix.Base semiring using (Matrix)
open import Matrix.Kronecker commutativeSemiring using (_⊗_; entry; sum-combine)
open import Algebra.Properties.Semiring.Sum semiring using (sum; sum-cong-≋; *-distribˡ-sum)
open import Algebra.MatrixContraction R using (act)
open import Algebra.SpecialContraction using (_⟨$⟩_)

kron-apply : ∀ {m n p r} (A : Matrix m n) (B : Matrix p r) (v : Fin (n ×ℕ r) → Carrier) (i : Fin m) (k : Fin p) →
  (act (A ⊗ B) ⟨$⟩ v) (combine i k) ≈ sum {n} (λ a → A i a * sum {r} (λ b → B k b * v (combine a b)))
kron-apply {m} {n} {p} {r} A B v i k =
  trans (sum-combine n (λ x → (A ⊗ B) (combine i k) x * v x))
    (sum-cong-≋ {n} (λ a → trans (sum-cong-≋ {r} (λ b → trans (*-congʳ (reflexive (entry A B i a k b))) (*-assoc _ _ _)))
                                  (sym (*-distribˡ-sum (A i a) (λ b → B k b * v (combine a b))))))

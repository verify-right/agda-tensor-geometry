{-# OPTIONS --safe --without-K #-}
-- Energy, the squared Frobenius norm of an integer matrix (the sum of
-- squares of all entries), scales by t² under entrywise scaling by an
-- integer t.
--
-- `energy` is not redefined here. It is `Matrix.Frobenius.energy`
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Frobenius.agda),
-- `energy A = tr (A · A ᵀ) = Σ_i Σ_j (A i j)²`, instantiated at the
-- commutative semiring of the integers in exactly the way
-- `Integer.TwoError` already instantiates it
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Integer/TwoError.agda).
-- Any other module that needs `energy` on integer matrices should open
-- the same instantiation below rather than defining a second `energy`.
module Arithmetic.EnergyScale where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Integer.Base using (ℤ; _*_)
import Data.Integer.Properties as Z
open import Data.Integer.Tactic.RingSolver using (solve-∀)
open import Relation.Binary.PropositionalEquality using (_≡_; sym)
open import Relation.Binary.PropositionalEquality.Properties using (module ≡-Reasoning)

-- The integers' commutative semiring, as used by Integer.TwoError.
private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Base (CommutativeSemiring.semiring R)
  using (Matrix; sum; sum-cong-≋; *-distribˡ-sum)
open import Matrix.Frobenius R using (energy)
open ≡-Reasoning

-- Entrywise scaling of an integer matrix by a scalar t. This is the one
-- primitive this file adds; `energy` itself already exists above.
scale : ∀ {m n} → ℤ → Matrix m n → Matrix m n
scale t A i j = t * A i j

private
  -- (t·x)² = t²·x², a ring identity.
  square-scale : ∀ t x → (t * x) * (t * x) ≡ (t * t) * (x * x)
  square-scale = solve-∀

-- energy(t·A) = t²·energy(A): scaling every entry by t scales each
-- square by t², and the scalar factor t² pulls out of both finite
-- sums that make up energy = Σ_i Σ_l (A i l)².
energy-scale : ∀ {m n} (t : ℤ) (A : Matrix m n) →
  energy (scale t A) ≡ (t * t) * energy A
energy-scale {m} {n} t A = begin
  energy (scale t A)
    ≡⟨⟩
  sum {m} (λ i → sum {n} (λ l → (t * A i l) * (t * A i l)))
    ≡⟨ sum-cong-≋ {m} (λ i → sum-cong-≋ {n} (λ l → square-scale t (A i l))) ⟩
  sum {m} (λ i → sum {n} (λ l → (t * t) * (A i l * A i l)))
    ≡⟨ sum-cong-≋ {m} (λ i → sym (*-distribˡ-sum {n} (t * t) (λ l → A i l * A i l))) ⟩
  sum {m} (λ i → (t * t) * sum {n} (λ l → A i l * A i l))
    ≡⟨ sym (*-distribˡ-sum {m} (t * t) (λ i → sum {n} (λ l → A i l * A i l))) ⟩
  (t * t) * sum {m} (λ i → sum {n} (λ l → A i l * A i l))
    ≡⟨⟩
  (t * t) * energy A
    ∎

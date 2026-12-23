{-# OPTIONS --safe --without-K #-}
-- Power catalysis for tensors with n legs: instance of Algebra.CatalyticOrder.
--
-- If X^(m+1) ≳ Y^(m+1) (legwise Kronecker powers, restriction), then X ⊗ C ≳ Y ⊗ C for
--     C = ⊕_{i ≤ m} X^i ⊗ Y^(m-i)
-- (`power-catalyst-tensor`).  The legwise product and direct sum satisfy the commutative semiring
-- laws up to restriction-equivalence and are monotone for the restriction order
-- (Arithmetic.TensorRestrictionSemiring), which is all that Algebra.CatalyticOrder uses.
-- The shape of C is not determined by the shapes of X and Y up to equality of vectors, so C is returned
-- with its shape (`power-catalyst-exists`).
-- Source: asymptotic-restriction and catalytic order of tensors, Christandl, Vrana, Zuiddam,
-- J. Amer. Math. Soc. 36 (2023), https://arxiv.org/abs/1709.07851 (catalytic restriction, §2); the
-- derivation from the power inequality is elementary and uses no cancellation.
open import Algebra.Bundles using (CommutativeSemiring)
open import Data.Nat.Base using (ℕ; suc)
module Arithmetic.TensorCatalyst {c ℓ} (R : CommutativeSemiring c ℓ) (n : ℕ) where

open import Level using (_⊔_)
open import Data.Vec.Base using (Vec; toList)
open import Data.Product.Base using (∃; _,_)
open import Tensor.Finite R using (Tensor)
open import Tensor.Restriction R using (restricts-refl; restricts-trans)
open import Arithmetic.TensorKronLaws R using (restricts-K)
open import Arithmetic.TensorDirectLaws R using (restricts-D)
open import Arithmetic.TensorRestrictionSemiring R n
import Algebra.CatalyticOrder as CO
open CO tensorSemiring _≳_ using (Monotone; pow; catalyst; power-catalyst) public

-- Restriction is a monotone preorder for ⊕ and ⊗ containing restriction-equivalence.
monotone : Monotone
monotone = record
  { incl = forth
  ; chain = restricts-trans
  ; +-monoʳ = λ a h → restricts-D (restricts-refl (tensor a)) h
  ; *-monoʳ = λ a h → restricts-K (restricts-refl (tensor a)) h
  }

power-catalyst-tensor : ∀ (X Y : PTensor) m → pow X (suc m) ≳ pow Y (suc m) →
  (X ⊗ catalyst X Y m) ≳ (Y ⊗ catalyst X Y m)
power-catalyst-tensor X Y m h = power-catalyst monotone X Y m h

-- The catalyst as a shape and a tensor.
power-catalyst-exists : ∀ (X Y : PTensor) m → pow X (suc m) ≳ pow Y (suc m) →
  ∃ λ (v : Vec ℕ n) → ∃ λ (C : Tensor (toList v)) → (X ⊗ (v ,ᵖ C)) ≳ (Y ⊗ (v ,ᵖ C))
power-catalyst-exists X Y m h = shape C , tensor C , power-catalyst-tensor X Y m h
  where C = catalyst X Y m

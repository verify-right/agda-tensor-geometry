{-# OPTIONS --safe --without-K #-}
-- The energy (squared Frobenius norm) of the r×r identity matrix is r,
-- and tensoring an integer matrix J with Iᵣ multiplies its energy by r.
--
-- `energy`, the Kronecker product `_⊗_` and `energy-product`
-- (energy (A ⊗ B) = energy A · energy B) are reused from
-- `Matrix.Frobenius` and `Matrix.Kronecker`
-- (https://github.com/verify-right/agda-linear-algebra/blob/e1633a8a3b0fa7303aada1072b2a004b98fa9303/src/Matrix/Frobenius.agda),
-- instantiated at the integers exactly as in `Arithmetic.EnergyScale`.
-- The identity matrix `I` and `delta-left` (Σ_l δ_il f_l = f_i) are from
-- `Matrix.Base`
-- (https://github.com/verify-right/agda-probability/blob/b5bea12e4cae7b862b6426b01753c6edfba2f9c1/src/Matrix/Base.agda).
module Arithmetic.EnergyIdentity where

open import Algebra.Bundles using (CommutativeRing; CommutativeSemiring)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (+_; _*_; 1ℤ; _+_)
import Data.Integer.Properties as Z
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; trans)

private
  R : CommutativeSemiring _ _
  R = CommutativeRing.commutativeSemiring Z.+-*-commutativeRing

open import Matrix.Kronecker R using (Matrix; I; _⊗_; tr; sum-cong-≋; delta-left)
open import Matrix.Frobenius R using (energy; energy-product)

-- tr Iᵣ = r. The diagonal of `I` is 1 by its recursive definition, so
-- the trace unfolds to 1 + 1 + … + 1, which is `+ r` definitionally
-- at each step (`+ 1 + + n` reduces to `+ suc n`).
trace-identity : ∀ r → tr (I {r}) ≡ + r
trace-identity zero = refl
trace-identity (suc r) = cong (λ x → 1ℤ + x) (trace-identity r)

-- energy Iᵣ = r. Row i of Iᵣ is the Kronecker delta δ_i, so its sum
-- of squares Σ_l δ_il · δ_il is δ_ii by `delta-left` (taking f = δ_i);
-- summing over i gives the trace.
energy-identity : ∀ r → energy (I {r}) ≡ + r
energy-identity r =
  trans (sum-cong-≋ {r} (λ i → delta-left i (λ l → I i l))) (trace-identity r)

-- energy (J ⊗ Iᵣ) = energy J · r, by `energy-product` with B = Iᵣ.
energy-⊗-identity : ∀ {m n} (J : Matrix m n) r →
  energy (J ⊗ I {r}) ≡ energy J * + r
energy-⊗-identity J r =
  trans (energy-product J (I {r})) (cong (energy J *_) (energy-identity r))

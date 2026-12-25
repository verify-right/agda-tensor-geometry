{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ)
open import Data.Integer.Base as ℤ using (ℤ)

-- Tensor form of the finite shifted fermion crossing.
--
-- For a `ShiftedFactorization rP rM` (`FermionShiftedCrossing`), with the four legs (i,y,j,z) of
-- `Fin size × Fin N × Fin size × Fin N`:
--   T⁺ = flat plus,   T⁻ = swapped minus  (partial transpose of `flat minus` in y,z),
--   shifted-identity : T⁺ + T⁻ ≈ δ(i,j) δ(y,z)                        (the `works` field),
--   plus-factor      : Factor rP (T⁺)   across (i,y)|(j,z),
--   minus-factor     : Factor rM (flat minus) across (i,y)|(j,z), and T⁻ is `flat minus` with
--                      y and z exchanged, so `minus-factor` is the factorization of T⁻ across (i,z)|(j,y).
-- With rP = (H+1)³ P and rM = (H+1)³ Q (`shifted-crossing-count`) these are the two channel bounds.
--
-- `size` counts the nonempty states of energy ≤ H; `size-<-D`: size < D n H (the vacuum is the
-- missing state). Equality `size ≡ D n H` is false.
--
-- Constructive counterpart of `Fermion.finite_factorization` (FermionTensor.lean) and
-- `Fermion.exists_integral_factors` in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionTensor.lean
-- Differences from the Lean: the factorization is the ring-generic `Tensor.CutRank.Factor` (no field
-- or rank function), and no `Fintype.card` equality; the state-count bound is an inequality.
module Arithmetic.FermionShiftedFactors {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (H E : ℕ) (s : ℤ) where

private module RR = CommutativeRing R
open import Arithmetic.FermionStateBridge R {n} H using (size)
open import Arithmetic.FermionPairedData R {n} H E s using (N)
open import Arithmetic.FermionShiftedCrossing R {n} H E s using (ShiftedFactorization)
open import Arithmetic.CrossingFlatten RR.commutativeSemiring using (flat; swapped; wires; flat-factor; flat-works)
open import Tensor.Finite RR.commutativeSemiring using (Tensor; _≈ᵗ_)
open import Tensor.CutRank RR.commutativeSemiring using (Factor)
open import Data.List.Base using (_∷_; [])

module _ {rP rM : ℕ} (sf : ShiftedFactorization rP rM) where
  open ShiftedFactorization sf

  T⁺ T⁻ : Tensor (size ∷ N ∷ size ∷ N ∷ [])
  T⁺ = flat plus
  T⁻ = swapped minus

  shifted-identity : (λ x → RR._+_ (T⁺ x) (T⁻ x)) ≈ᵗ wires size N
  shifted-identity = flat-works {f = plus} {g = minus} works

  plus-factor : Factor {size ∷ N ∷ []} {size ∷ N ∷ []} rP T⁺
  plus-factor = flat-factor plus

  minus-factor : Factor {size ∷ N ∷ []} {size ∷ N ∷ []} rM (flat minus)
  minus-factor = flat-factor minus

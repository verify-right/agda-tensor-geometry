{-# OPTIONS --safe --without-K #-}
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base as ℕ using (ℕ; suc)
open import Data.Integer.Base as ℤ using (ℤ)

-- The finite shifted crossing of the fermion, over any commutative ring.
--
-- For n modes, label energy bound H, external energy bound E and shift s, the cuts
--   plus  : Cut size N ((H+1)³ · P),   minus : Cut size N ((H+1)³ · Q),
-- P = |states (E+H+2s)|, Q = |states (E+H−2s)|, N = |states E|, size = |nonempty states of energy ≤ H|,
-- satisfy `Works`: for all i j y z,
--   δ(i,j) δ(y,z) = eval plus ((i,j),y,z) + eval minus ((i,j),z,y).
-- Equivalently, T⁺ = eval plus and T⁻ = eval minus ∘ rev add up to the identity, T⁺ factors through
-- (H+1)³·P coordinates across the cut (i,y)|(j,z), and T⁻ through (H+1)³·Q coordinates across the
-- same cut of the partial transpose. The bound on the rank over a finite field is `Arithmetic.CrossingRank.bound`.
-- The hypothesis `Crossing n` is the Laurent crossing identity of `FermionCoefficientIdentity`.
--
-- Constructive counterpart of `Fermion.exists_integral_factors` (FermionFactor.lean) and
-- `Fermion.finite_factorization` (FermionTensor.lean) in
-- https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/FermionTensor.lean
-- Differences from the Lean: the base change to a field is the genericity in R (the construction
-- uses only the ring homomorphism ℤ → R); `Matrix (Label H) ℤ` with inverse `B` is the explicit
-- left inverse of `FermionStateBridge`; the Lean `Fintype.card` bookkeeping is `Channel` sizes b·(A·P).
module Arithmetic.FermionShiftedCrossing {c ℓ} (R : CommutativeRing c ℓ) {n : ℕ} (H E : ℕ) (s : ℤ) where

open import Data.Nat.Base as ℕ using (ℕ; suc; _^_)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Arithmetic.FermionModes using (blockMode)
open import Level using (_⊔_)
open import Relation.Binary.PropositionalEquality as P using (_≡_)

private module RR = CommutativeRing R
open import Arithmetic.FermionStateBridge R {n} H using (size; crossing; B)
open import Arithmetic.FermionPairedData R {n} H E s using (D; N; P; Q; b; A; paired-of)
open import Arithmetic.FermionCoefficientIdentity n using (Crossing; pairing; coefficient-identity; coefficient-identity-lookup)
open import Arithmetic.Crossing RR.commutativeSemiring using (Cut; Works)
open import Arithmetic.CrossingRowMap RR.commutativeSemiring using (row)
open import Arithmetic.FermionPairedAssembly RR.commutativeSemiring using (Data; plusCut; minusCut)
open import Arithmetic.FermionChannels RR.commutativeSemiring using (module Assembly)


-- Channel counts rP, rM of the two cuts.
record ShiftedFactorization (rP rM : ℕ) : Set (c ⊔ ℓ) where
  field
    plus  : Cut size N rP
    minus : Cut size N rM
    works : Works plus minus

private
  cube : ∀ h p → (1 ℕ.+ h) ℕ.* (1 ℕ.+ h) ℕ.* ((1 ℕ.+ h) ℕ.* p) ≡ (1 ℕ.+ h) ℕ.* ((1 ℕ.+ h) ℕ.* ((1 ℕ.+ h) ℕ.* 1)) ℕ.* p
  cube = solve-∀

-- Lean `Fermion.finite_factorization`, over any commutative ring.
shifted-crossing : Crossing → ShiftedFactorization (b ℕ.* (A ℕ.* P)) (b ℕ.* (A ℕ.* Q))
shifted-crossing cr = record
  { plus = row B (Assembly.plus T pc mc) ; minus = row B (Assembly.minus T pc mc)
  ; works = crossing (Assembly.plus T pc mc) (Assembly.minus T pc mc) (paired-of (coefficient-identity-lookup {pairing} {blockMode} (coefficient-identity cr) )) }
  where T = Data.tag D ; pc = plusCut D ; mc = minusCut D

-- Channel count (H+1)³ · P.
shifted-crossing-count : ShiftedFactorization (b ℕ.* (A ℕ.* P)) (b ℕ.* (A ℕ.* Q)) → 
  ShiftedFactorization (suc H ^ 3 ℕ.* P) (suc H ^ 3 ℕ.* Q)
shifted-crossing-count = P.subst₂ ShiftedFactorization (cube H P) (cube H Q)

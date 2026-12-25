{-# OPTIONS --safe --without-K #-}
-- The supercommutator of two normal-ordered fermion products as a single sum
-- over matchings.
--
--   supercommutator-sum :
--     normal l * normal r - (-1)^(|l||r|) • (normal r * normal l)
--       = Σ_{S ∈ matchings l r} (wS κ S - wS κᵀ S) • normal (residual S).
--
-- The fermion operators with kernel κ x y = I y x (`Arithmetic.FermionWick`)
-- instantiate `Algebra.WickReverseSum.Bridge.supercommutator-sum`.
--
-- Source: Lean `Fermion.supercommutator_apply_eq_sum` in openai_math
-- `lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickCommutator.lean`
-- (https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/LinearAlgebra/SpectralBooks/Fermion/WickCommutator.lean).
-- Differences: the identity is stated in the endomorphism ring, not entrywise
-- on a Fock matrix, and the sum is over the enumeration `splits l r`
-- with weights `wS` (`Algebra.WickReverseWeight`).
open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (ℕ)
module Arithmetic.FermionWickReverse {c ℓ} (R : CommutativeRing c ℓ) (n : ℕ) where

open import Arithmetic.FermionBasis using (State)
open import Data.Bool.Base using (true; false)
open import Arithmetic.FermionWick R n using (op; κ; hac; haa; hcc)
open import Algebra.LinearEndomorphism R (State n) using (End; centralEmbedding)
open import Algebra.WickReverseSum R End centralEmbedding (op true) (op false) hcc haa
open Bridge κ hac using (supercommutator-sum) public

{-# OPTIONS --safe --without-K #-}
-- The rank of the flattening across a cut does not increase under restriction.
--
-- If T = (A₁ ⊗ … ⊗ A_k)·S with the matrices of the legs on the left of the cut and on the right of the cut
-- chosen independently (`CutRestricts S T`), then rank (flatten T) ≤ rank (flatten S).
-- Proof: S has a cut factorization of size rank (flatten S) (`factor-flatten`); `factor-mono` carries it to T;
-- a cut factorization of size r bounds the flattening rank by r (`rank-flatten-≤`).
-- This discharges the restriction half of the client obligation stated in `Tensor.CutSpectrum`.
-- Source: `Restricts.flatRank_le` (asymptotic-tensor-rank-semicontinuity, MaxRankBound.lean).
open import Algebra.Structures using (IsCommutativeRing)
open import Data.Nat.Base using (ℕ)
open import Data.Fin.Base using (Fin)
open import Data.Product.Base using (∃)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_)
module Tensor.CutFlattenMono {q : ℕ}
  {_⊕_ _⊗_ : Fin q → Fin q → Fin q} {⊖_ : Fin q → Fin q} {𝟘 𝟙 : Fin q}
  (isField : IsCommutativeRing _≡_ _⊕_ _⊗_ ⊖_ 𝟘 𝟙)
  (inverse : ∀ x → x ≢ 𝟘 → ∃ λ y → _⊗_ x y ≡ 𝟙)
  (nontrivial : 𝟙 ≢ 𝟘) where

open import Algebra.Bundles using (CommutativeRing)
open import Data.Nat.Base using (_≤_)
open import Data.Fin.Properties using (_≟_)
open import LinearAlgebra.Elimination isField _≟_ inverse using (module Solve)
open import Tensor.CutFlatten isField inverse nontrivial using (flatten; rank-flatten-≤; factor-flatten)
open import Tensor.CutRank (CommutativeRing.commutativeSemiring (record { isCommutativeRing = isField })) using (CutRestricts; factor-mono)

rank-flatten-mono : ∀ {ds es ds′ es′} {S T} → CutRestricts {ds} {es} {ds′} {es′} S T →
  Solve.rank (flatten {ds′} {es′} T) ≤ Solve.rank (flatten {ds} {es} S)
rank-flatten-mono r = rank-flatten-≤ (factor-mono r (factor-flatten _))

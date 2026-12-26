{-# OPTIONS --safe --without-K #-}
-- Uniqueness of the first Harder–Narasimhan step for saturated sublattices of ℤⁿ.
--
-- Setting. `Sat n` (`Arithmetic.SaturatedSublattice`) presents a saturated sublattice F ⊆ ℤⁿ by a basis B with an
-- integral left inverse P. Its rank is the number of columns and its covolume² is det (BᵀB) (`Stuhler.IntegerCovolume.covol²`).
-- The slope order and `IsMax` are those of `Arithmetic.IrreducibleSemistable`.
--
-- Results.
--   * `integer-family`: the saturated sublattices of ℤⁿ form a `SumMeetFamily≈` (closure under sum and intersection,
--     rank additivity, covol² supermodularity, equal-rank inclusion), with no hypothesis beyond the lattice itself.
--     Supermodularity is `Arithmetic.IntersectionBasis.supermodular-saturated` (Stuhler 1976) with its rank bookkeeping
--     exposed; positivity of covol² is `Arithmetic.CovolumePositive.covol²-pos`.
--   * `hn-unique-ℤ`: two first HN steps F, G of ℤⁿ (`IsMax`) span the same lattice: F ⊆ G and G ⊆ F.
-- No enumeration of sublattices and no function extensionality is used. Existence of a first step is a separate matter
-- (`Arithmetic.HNProducer`, which needs a finite enumeration of the candidates).
-- The equality is span equality: the bases B_F and B_G may differ by a unimodular matrix.
-- Source: Chen–Yuan, arXiv:2611.28474v2; U. Stuhler, Arch. Math. 27 (1976), 604–610.
module Arithmetic.HNIntegerLattice where

open import Data.Nat.Base using (ℕ)
import Data.Integer.Properties as ZP
open import Data.Product.Base using (_×_)
open import Matrix.SumIndependence ZP.+-*-commutativeRing using (left-inverse-independent)
open import Arithmetic.IrreducibleSemistable using (IsMax)
open import Arithmetic.HNMergeUpTo using (SumMeetFamily≈; module Merge≈)
open import Arithmetic.SaturatedSublattice
open import Arithmetic.CovolumePositive using (covol²-pos)
open Sat

integer-family : ∀ n → SumMeetFamily≈ {Sat n} rank covol²ˢ
integer-family n = family (λ F → covol²-pos (B F) (left-inverse-independent {A = B F} (P F) (retract F)))

hn-unique-ℤ : ∀ {n} {F G : Sat n} → IsMax rank covol²ˢ F → IsMax rank covol²ˢ G → (F ⊆ G) × (G ⊆ F)
hn-unique-ℤ {n} {F} {G} = Merge≈.hn-unique≈ (integer-family n) {F} {G}

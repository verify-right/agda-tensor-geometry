{-# OPTIONS --safe --without-K #-}
-- Variational characterisation on the subspaces of F₂²: the HN flag against itself and against 0 ⊂ B ⊂ F₂².
--
-- H = (0 ⊂ A ⊂ F₂², grades 3, 2). Against its own chain, D2 = 0 and J(H) ≤ J(H) (`self-d2`);
-- `Variational.minimal` and `grades-match` are then instantiated: every cell of positive
-- multiplicity has equal grades. Against 0 ⊂ B ⊂ F₂² (grades 3, 2 for D′ in `F2StabilityExample`)
-- D2 = 2 > 0 (see `F2StabilityExample`), so that flag is not a minimiser.
module Presentation.F2VariationalExample where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Integer.Base using (ℤ; +_) renaming (_≤_ to _≤ᶻ_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Algebra.Bundles using (CommutativeRing)
open import Presentation.F2Example
open CommutativeRing F₂ using (isCommutativeRing)
open import Presentation.Subspace isCommutativeRing inverse nontrivial 2
import HN.Variational subspaces as Var
import HN.Flag subspaces as FL
import HN.GradeOrder subspaces as GO

module V = Var.Core dimension strict D (W.Dμ-cong μ) (W.Dμ-super μ) {Bot} {Top}
module F = FL.Core dimension strict D (W.Dμ-cong μ) (W.Dμ-super μ)
module G = GO.Core dimension strict D (W.Dμ-cong μ) (W.Dμ-super μ)

module Self = V.Against series (F.chainH series) (F.chain-up series) (F.lenH series) (G.gradeC series)
  (F.chain-lo series) (F.chain-hi series) (≤-id {Bot}) (F.chain-end series) (G.gradeC-desc series)

self-d2 : Self.E.D2 ≡ + 0
self-d2 = refl

self-minimal : Self.JH ≤ᶻ Self.J
self-minimal = Self.minimal

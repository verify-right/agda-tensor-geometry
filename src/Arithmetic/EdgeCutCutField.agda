{-# OPTIONS --safe --without-K #-}
-- The field `cut` of NodeGeomHyp (Arithmetic.NodeGeomWidth) for the edge cut mk-cut of Z ++ E,
-- E = [x₁, x₂] the ordered crossings (Arithmetic.EdgeCutCrossingsOrdered.crossings-ordered), over the
-- universe LU.pts (Z ++ E) of Arithmetic.ListUniverse. The statement is the type of the field
-- with p, q the sites i, j of x₂, x₁ (chord diff (P q) (P p)); it holds for every K.
module Arithmetic.EdgeCutCutField where

open import Arithmetic.ConvexSplit using (Point; diff)
open import Arithmetic.CutData using (CutData)
open import Arithmetic.CutMasks using (closedSide⁺; closedSide⁻; meet)
open import Arithmetic.EdgeCutCrossingsOrdered using (crossings-ordered; ordered-x₁; ordered-x₂)
open import Arithmetic.EdgeCutCut using (core)
open import Arithmetic.EdgeCutGeometry using (Crossings; mk-cut)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PointCutTree using (PCut)
open import Arithmetic.PointUniverse using (maskOf)
import Arithmetic.ListUniverse as LU
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (_∪_)
open import Data.List.Base using (List; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Rational.Base using (0ℚ; _<_)
open import Data.Vec.Base using (lookup)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_)

module _ (p q : Point) (Z : List Point) {a b : Point} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
  (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ)
  (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) where

  private
    cr = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
    W = Z ++ Crossings.E cr
    U = LU.pts W
    c = mk-cut cr a∈ a⁺ b∈ b⁻

  cut-field : ∀ {i j : Fin (LU.size W)} → lookup U i ≡ Crossings.x₂ cr → lookup U j ≡ Crossings.x₁ cr →
    CutData (lookup U)
      (closedSide⁺ (V.map (PCut.sg c) U) (maskOf U W) (maskOf U (PCut.E c)))
      (closedSide⁻ (V.map (PCut.sg c) U) (maskOf U W) (maskOf U (PCut.E c)))
      (maskOf U W ∪ maskOf U (PCut.E c))
      (meet (V.map (PCut.sg c) U) (maskOf U W) (maskOf U (PCut.E c)))
      (diff (lookup U i) (lookup U j))
  cut-field ei ej = core p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q U (Crossings.x₁ cr) (Crossings.x₂ cr)
    (ordered-x₁ p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q) (ordered-x₂ p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q) (LU.covers W) ei ej

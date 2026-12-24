{-# OPTIONS --safe --without-K #-}
-- Each crossing of the line of (p, q) with conv Z lies on a segment between two points of Z.
--
-- The ordered crossings (Arithmetic.EdgeCutCrossingsOrdered.crossings-ordered) are those of the cut X
-- of the polygon of Z ∪ C, which agree with the crossings c₁, c₂ of the cut of the hull polygon of
-- Z up to order (`identification`, c₁ ≠ c₂ since x₁ X ≠ x₂ X). By
-- Arithmetic.CutCrossEdgeSites each of c₁, c₂ lies on an edge of the hull polygon, whose
-- endpoints are points of Z.
--
-- Theorem `crossing-edge` (discharges the hypothesis `edges` of Arithmetic.A9Induction.Hyp‴):
--   CrossingEdge Z (Crossings.E (crossings-ordered p q Z …)).
module Arithmetic.EdgeCutCrossingEdge where

open import Arithmetic.ConvexSplit using (Point; add; scale)
import Arithmetic.CutDataCrossings as CDC
open import Arithmetic.CrossingEnds using (module Ends; drop-chord; ident-map)
open import Arithmetic.CutCrossEdgeSites using (crossing₁-sites; crossing₂-sites)
open import Arithmetic.EdgeCutCrossingsOrdered using (module Setup; crossings-ordered; ordered-x₁; ordered-x₂)
open import Arithmetic.EdgeCutGeometry using (Crossings)
open import Arithmetic.EdgeCutLine using (member)
open import Arithmetic.EdgeCutNodeHyp using (CrossingEdge)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥)
open import Data.Fin.Subset using (⊤) renaming (_∈_ to _∈ˢ_)
open import Data.Fin.Subset.Properties using (∈⊤)
open import Data.List.Base using (List; _∷_; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_; _×_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_; _+_; _*_; _≤_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.WalkTelescope using (QPlane)
open Calc QPlane using (Conv)

module _ (p q : Point) (Z : List Point) {a b : Point} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
  (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ)
  (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) where

  private
    module S = Setup p q Z a∈ a⁺ b∈ b⁻
    module CO = S.CO
    cr = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
    oX₁ : Crossings.x₁ cr ≡ CO.x₁X
    oX₁ = ordered-x₁ p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
    oX₂ : Crossings.x₂ cr ≡ CO.x₂X
    oX₂ = ordered-x₂ p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q

    c₁ c₂ : Point
    c₁ = CO.c₁
    c₂ = CO.c₂

    ch₁ : ∃ λ α → ∃ λ β → α + β ≡ 1ℚ × Crossings.x₁ cr ≡ add (scale α c₁) (scale β c₂)
    ch₁ = drop-chord oX₁ (CDC.line-chord S.pts S.u S.c ⊤ S.ne {proj₁ S.ib} {proj₁ S.ia} ∈⊤ ∈⊤ S.below S.above CO.x₁X-conv CO.x₁X-line)

    ch₂ : ∃ λ α → ∃ λ β → α + β ≡ 1ℚ × Crossings.x₂ cr ≡ add (scale α c₁) (scale β c₂)
    ch₂ = drop-chord oX₂ (CDC.line-chord S.pts S.u S.c ⊤ S.ne {proj₁ S.ib} {proj₁ S.ia} ∈⊤ ∈⊤ S.below S.above CO.x₂X-conv CO.x₂X-line)

    ident : (c₁ ≡ c₂ → ⊥) → (Crossings.x₁ cr ≡ c₁ × Crossings.x₂ cr ≡ c₂) ⊎ (Crossings.x₁ cr ≡ c₂ × Crossings.x₂ cr ≡ c₁)
    ident nc = ident-map oX₁ oX₂ (CO.identification nc)

    sites : ∀ {c} → (∃ λ i → ∃ λ j → i ∈ˢ ⊤ × j ∈ˢ ⊤ × Conv (∈L (V.lookup S.pts i ∷ V.lookup S.pts j ∷ [])) c) →
      ∃ λ u → ∃ λ v → u ∈ Z × v ∈ Z × Conv (∈L (u ∷ v ∷ [])) c
    sites (i , j , _ , _ , cv) = _ , _ , member Z i , member Z j , cv

    e₁ : ∃ λ u → ∃ λ v → u ∈ Z × v ∈ Z × Conv (∈L (u ∷ v ∷ [])) c₁
    e₁ = sites (crossing₁-sites S.pts S.u S.c ⊤ S.ne {proj₁ S.ib} {proj₁ S.ia} ∈⊤ ∈⊤ S.below S.above)

    e₂ : ∃ λ u → ∃ λ v → u ∈ Z × v ∈ Z × Conv (∈L (u ∷ v ∷ [])) c₂
    e₂ = sites (crossing₂-sites S.pts S.u S.c ⊤ S.ne {proj₁ S.ib} {proj₁ S.ia} ∈⊤ ∈⊤ S.below S.above)

  crossing-edge : CrossingEdge Z (Crossings.E cr)
  crossing-edge = Ends.edge Z (Crossings.x₁ cr) (Crossings.x₂ cr) c₁ c₂ (Crossings.x₁≢x₂ cr) ch₁ ch₂ ident e₁ e₂

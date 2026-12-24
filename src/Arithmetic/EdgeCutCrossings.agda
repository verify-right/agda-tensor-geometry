{-# OPTIONS --safe --without-K #-}
-- The crossings of a line with the hull of a list of points, without a chord hypothesis.
--
-- Setting. Z is a list of points with a ∈ Z strictly left and b ∈ Z strictly right of the
-- line of (p, q), and the line meets conv Z in two distinct points: p ≠ q lie in conv Z.
-- The list Z is a site vector (Data.Vec.fromList) with all sites selected.
--
-- Theorem `crossings-of-polygon`: Crossings p q Z.
-- Proof. With u = edgeN p q and c = edgeK p q, orient p q x = c − ⟨u,x⟩ (orient-affine), so
-- a, b lie strictly on the two sides of ⟨u,·⟩ = c. Arithmetic.CutDataCrossings.line-chord
-- states that conv Z ∩ {⟨u,·⟩ = c} lies in the segment [x₁, x₂] of the crossings of the
-- polygon of Z; this is the chord property LH of Arithmetic.EdgeCutHalf. The crossings are
-- distinct: otherwise p and q, which lie on the line in conv Z, would both equal x₁.
module Arithmetic.EdgeCutCrossings where

open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add; scale)
import Arithmetic.CutDataCrossings as CDC
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.EdgeCutGeometry using (Crossings)
open import Arithmetic.EdgeCutHalf using (crossings-of-LH)
open import Arithmetic.EdgeCutLine
open import Arithmetic.SegmentEndpoints using (Seg)
open import Arithmetic.HullHalfPlane using (edgeN; edgeK; orient-affine)
open import Arithmetic.Orientation using (orient; orient-same₂; orient-same₃)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.ProjectionChain using (dot)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥)
open import Data.Fin.Base using (Fin; zero; suc)
open import Data.Fin.Subset using (⊤; Nonempty) renaming (_∈_ to _∈ˢ_)
open import Data.Fin.Subset.Properties using (∈⊤)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ; _<_; _≤_; _-_; _+_; _*_)
import Data.Rational.Properties as Q
open import Data.Rational.Tactic.RingSolver using (solve-∀)
import Data.Vec.Base as V
open import Data.Vec.Membership.Propositional.Properties using (∈-fromList⁻; ∈-lookup)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)

open Calc QPlane using (Conv; gen; conv-mono; conv-mix)

module _ (p q : Point) (Z : List Point) {a b : Point} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
  (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ)
  (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) where

  private
    pts = V.fromList Z
    u = edgeN p q
    c = edgeK p q
    ia = index Z a∈
    ib = index Z b∈
    ne : Nonempty {length Z} ⊤
    ne = proj₁ ia , ∈⊤

    side : ∀ x → orient p q x ≡ c - dot u x
    side = orient-affine p q

    a<c : dot u (V.lookup pts (proj₁ ia)) < c
    a<c = lt-sub (subst (0ℚ <_) (trans (cong (orient p q) (sym (proj₂ ia))) (side _)) a⁺)

    c<b : c < dot u (V.lookup pts (proj₁ ib))
    c<b = gt-sub (subst (_< 0ℚ) (trans (cong (orient p q) (sym (proj₂ ib))) (side _)) b⁻)


    x₁ x₂ : Point
    x₁ = CDC.crossing₁ pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b
    x₂ = CDC.crossing₂ pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b

    on₁ : orient p q x₁ ≡ 0ℚ
    on₁ = trans (side x₁) (line-on (CDC.crossing₁-line pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b))

    on₂ : orient p q x₂ ≡ 0ℚ
    on₂ = trans (side x₂) (line-on (CDC.crossing₂-line pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b))

    chord : ∀ {x} → InHull Z x → orient p q x ≡ 0ℚ →
      ∃ λ α → ∃ λ β → 0ℚ ≤ α × 0ℚ ≤ β × α + β ≡ 1ℚ × x ≡ add (scale α x₁) (scale β x₂)
    chord {x} h l = CDC.line-chord pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b (hull-sites Z h) (dot-on-line (trans (sym (side x)) l))

    open Chord p q Z x₁ x₂ chord using (LH; distinct)

  -- Abstract: clients use the fields of Crossings and must not unfold the cut of the polygon.
  abstract
    crossings-of-polygon : Crossings p q Z
    crossings-of-polygon = crossings-of-LH p q Z x₁ x₂ on₁ on₂ (in-Z Z (CDC.crossing₁-conv pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b)) (in-Z Z (CDC.crossing₂-conv pts u c ⊤ ne {proj₁ ia} {proj₁ ib} ∈⊤ ∈⊤ a<c c<b)) (distinct ip iq p≢q) LH

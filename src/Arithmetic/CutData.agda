{-# OPTIONS --safe --without-K #-}
-- Cut data of a mask cut: the hypotheses of WidthMask.Cutting.wMask-cut.
--
-- For site positions P, three masks Z⁺, Z⁻, Zc (the closed sides and the whole
-- site set Z ∪ C), a cut X of a closed walk with edges D′ ++ U′
-- (Arithmetic.ClipDecomp.Cut), polygons Q⁺, Q⁻, Qc whose edges are those of the
-- clipped walk, the cut-off walk closed by its chord, and the whole walk (up to
-- permutation), and equalities of the site hulls of the masks with the vertex
-- hulls of the polygons. `chord-eq` identifies the chord Σ run X with a given vector.
-- Arithmetic.CutDataOf constructs it.
open import Data.Nat.Base using (ℕ)
module Arithmetic.CutData {N : ℕ} where

open import Arithmetic.ClipDecomp using (Cut)
open import Arithmetic.ClipPerimeter using (run; clipped)
open import Arithmetic.ClipWidthCut using () renaming (sites to msites)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.PolygonNormalize using (dropZero)
open import Arithmetic.PolygonPerimeter using (sumV)
open import Arithmetic.ProjectionChain using (Polygon; edges; vertices; neg)
import Arithmetic.ProjectionChain as PC
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_)
open import Data.Rational.Base using (ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_)

open Calc QPlane using (Conv)

module _ (P : Fin N → Point) where
  private Mask = Subset N

  record CutData (Z⁺ Z⁻ Zc K : Mask) (chord : Point) : Set where
    field
      {u} : PC.Vec
      {c} : ℚ
      {p₀} : Point
      {D′ U′} : List PC.Vec
      X : Cut u c p₀ D′ U′
      Q⁺ Q⁻ Qc : Polygon
      q⁺ q⁻ qc : PC.Vec
      pc : edges Qc ↭ D′ ++ U′
      p⁺ : edges Q⁺ ↭ dropZero (clipped X)
      p⁻ : edges Q⁻ ↭ dropZero (run X ++ neg (sumV (run X)) ∷ [])
      f⁺ : ∀ {x} → Conv (msites P Z⁺) x → Conv (∈L (vertices q⁺ (edges Q⁺))) x
      g⁺ : ∀ {x} → Conv (∈L (vertices q⁺ (edges Q⁺))) x → Conv (msites P Z⁺) x
      f⁻ : ∀ {x} → Conv (msites P Z⁻) x → Conv (∈L (vertices q⁻ (edges Q⁻))) x
      g⁻ : ∀ {x} → Conv (∈L (vertices q⁻ (edges Q⁻))) x → Conv (msites P Z⁻) x
      fc : ∀ {x} → Conv (msites P Zc) x → Conv (∈L (vertices qc (edges Qc))) x
      gc : ∀ {x} → Conv (∈L (vertices qc (edges Qc))) x → Conv (msites P Zc) x
      chord-eq : sumV (run X) ≡ chord

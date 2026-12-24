{-# OPTIONS --safe --without-K #-}
-- The crossings of the cut of the polygon of Z lie on segments between sites of Z.
--
-- Let X₀ be the cut of the hull polygon of Z by the line ⟨u,·⟩ = c (Arithmetic.CutDataCrossings.X₀)
-- with crossings x₁ X₀, x₂ X₀. The walk of X₀ is a rotation of the closed walk of
-- `hullPolygon`, whose vertices are sites of Z (Arithmetic.HullPolygon.hullPolygon-vertices,
-- Arithmetic.PlanarModelNE.hullModel-vertices). By Arithmetic.CutCrossEdge each crossing lies on
-- an edge of this walk.
--
-- Theorem `crossing₁-sites`, `crossing₂-sites`:
--   ∃ i j. i, j ∈ Z and the crossing lies in conv {pts i, pts j}.
module Arithmetic.CutCrossEdgeSites where

open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipRotateSorted using (TOrderedRotation; SortedRotation)
open import Arithmetic.ClipWholeHull using (rot-out)
open import Arithmetic.ClipHull using (x₁; x₂)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.CutCrossEdge using (cross₁-edge; cross₂-edge)
import Arithmetic.CutDataCrossings as CDC
import Arithmetic.CutDataOf as CD
open import Arithmetic.PlanarModelNE using (PlanarModelNE; hullModel; hullModel-vertices)
open import Arithmetic.ProjectionChain using (Vec; dot; vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Empty using (⊥-elim)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; Nonempty; _∈_; _∪_; ⊥)
open import Data.Fin.Subset.Properties using (x∈p∪q⁺; x∈p∪q⁻; ∉⊥)
open import Data.List.Base using (_∷_; []; _++_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ₗ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_×_; _,_; ∃; proj₁; proj₂)
open import Data.Rational.Base using (ℚ; _<_)
open import Data.Sum.Base using (inj₁; inj₂; [_,_]′)
import Data.Vec.Base as V
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open Calc QPlane using (Conv)

module _ {n : ℕ} (pts : V.Vec Point n) (u : Vec) (c : ℚ) (Z : Subset n) (ne : Nonempty Z)
  {a b : Fin n} (ma : a ∈ Z) (mb : b ∈ Z)
  (a<c : dot u (V.lookup pts a) < c) (c<b : c < dot u (V.lookup pts b)) where

  private
    P₀ = V.lookup pts
    Zc₀ = Z ∪ ⊥
    neZc₀ : Nonempty Zc₀
    neZc₀ = proj₁ ne , x∈p∪q⁺ (inj₁ (proj₂ ne))
    R = SortedRotation.base (TOrderedRotation.sorted (CD.rotOf {n} P₀ Zc₀ u))
    X₀ = CDC.X₀ pts u c Z ne {a} {b} ma mb a<c c<b

    ∪⊥⁻ : ∀ {i} → i ∈ Zc₀ → i ∈ Z
    ∪⊥⁻ {i} m = [ (λ mz → mz) , (λ m⊥ → ⊥-elim (∉⊥ m⊥)) ]′ (x∈p∪q⁻ Z ⊥ m)

    -- A vertex of the rotated walk is a site of Z.
    walk-site : ∀ {v} → v ∈ₗ vertices (CD.startOf {n} P₀ Zc₀ u) (Rotation.D R ++ Rotation.U R) →
      ∃ λ i → i ∈ Z × P₀ i ≡ v
    walk-site m with hullModel-vertices P₀ neZc₀ (rot-out R (PlanarModelNE.base (hullModel P₀) Zc₀) m)
    ... | i , i∈ , eq = i , ∪⊥⁻ i∈ , eq

    on-sites : ∀ {x} → (∃ λ s → ∃ λ t → s ∈ₗ vertices (CD.startOf {n} P₀ Zc₀ u) (Rotation.D R ++ Rotation.U R) ×
        t ∈ₗ vertices (CD.startOf {n} P₀ Zc₀ u) (Rotation.D R ++ Rotation.U R) × Conv (∈L (s ∷ t ∷ [])) x) →
      ∃ λ i → ∃ λ j → i ∈ Z × j ∈ Z × Conv (∈L (P₀ i ∷ P₀ j ∷ [])) x
    on-sites (s , t , sm , tm , cv) = go (walk-site sm) (walk-site tm) cv
      where
      go : ∀ {x s t} → (∃ λ i → i ∈ Z × P₀ i ≡ s) → (∃ λ j → j ∈ Z × P₀ j ≡ t) → Conv (∈L (s ∷ t ∷ [])) x →
        ∃ λ i → ∃ λ j → i ∈ Z × j ∈ Z × Conv (∈L (P₀ i ∷ P₀ j ∷ [])) x
      go (i , i∈ , refl) (j , j∈ , refl) cv = i , j , i∈ , j∈ , cv

  crossing₁-sites : ∃ λ i → ∃ λ j → i ∈ Z × j ∈ Z × Conv (∈L (P₀ i ∷ P₀ j ∷ [])) (CDC.crossing₁ pts u c Z ne {a} {b} ma mb a<c c<b)
  crossing₁-sites = on-sites (cross₁-edge X₀)

  crossing₂-sites : ∃ λ i → ∃ λ j → i ∈ Z × j ∈ Z × Conv (∈L (P₀ i ∷ P₀ j ∷ [])) (CDC.crossing₂ pts u c Z ne {a} {b} ma mb a<c c<b)
  crossing₂-sites = on-sites (cross₂-edge X₀)

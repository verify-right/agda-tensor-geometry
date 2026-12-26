{-# OPTIONS --safe --without-K #-}
-- The hull of the sites of Y is the hull of the vertices of any rotation of
-- the boundary walk of a polygon model of Y.
--
-- Data. A polygon model (Arithmetic.PlanarModelNE) gives, for each
-- nonempty site set Y, a polygon `poly Y` with start `base Y` whose vertex hull is the
-- hull of the sites. A rotation R of its edges (Arithmetic.ClipRotate.Rotation)
-- is the closed walk D ++ U from `base Y + Σ c`, where edges = c ++ d and
-- d ++ c = D ++ U.
--
--   whole-⊆  Conv (sites Y) ⊆ Conv (vertices of the rotated walk),
--   whole-⊇  every vertex of the rotated walk lies in Conv (sites Y).
--
-- These are the `whole⁺`, `whole⁻` hypotheses of Arithmetic.ClipSideHulls
-- when the start p₀ of the cut is `rot-start`.
module Arithmetic.ClipWholeHull where

open import Arithmetic.PointGroup using (add-assoc; add-comm; add-identityʳ)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipWidthCut using (sites)
open import Arithmetic.PlanarModelNE using (PlanarModelNE)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.PolygonRotate using (rotate-closed)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; closed; vecSum; vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset; Nonempty)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ₗ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (0ℚ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)

open Calc QPlane using (Conv; gen; conv-mono)

private
  vecSum≡sumV : ∀ E → vecSum E ≡ sumV E
  vecSum≡sumV [] = refl
  vecSum≡sumV (e ∷ es) = cong (λ v → add e v) (vecSum≡sumV es)

-- The start of the rotated walk.
rot-start : ∀ {P u} → Rotation P u → Vec → Vec
rot-start R p = add p (sumV (Rotation.c R))

module _ {P : Polygon} {u : Vec} (R : Rotation P u) where

  private
    cl : sumV (Rotation.c R ++ Rotation.d R) ≡ (0ℚ , 0ℚ)
    cl = trans (cong sumV (sym (Rotation.split R))) (trans (sym (vecSum≡sumV (edges P))) (closed P))

    cl′ : sumV (Rotation.d R ++ Rotation.c R) ≡ (0ℚ , 0ℚ)
    cl′ = trans (sumV-++ (Rotation.d R) (Rotation.c R))
      (trans (add-comm (sumV (Rotation.d R)) (sumV (Rotation.c R)))
        (trans (sym (sumV-++ (Rotation.c R) (Rotation.d R))) cl))

    back : ∀ p → add (add p (sumV (Rotation.c R))) (sumV (Rotation.d R)) ≡ p
    back p = trans (add-assoc p (sumV (Rotation.c R)) (sumV (Rotation.d R)))
      (trans (cong (add p) (trans (sym (sumV-++ (Rotation.c R) (Rotation.d R))) cl)) (add-identityʳ p))

  -- The vertices of the polygon are vertices of the rotated walk.
  rot-in : ∀ p {x} → x ∈ₗ vertices p (edges P) → x ∈ₗ vertices (rot-start R p) (Rotation.D R ++ Rotation.U R)
  rot-in p m = subst (λ l → _ ∈ₗ vertices (rot-start R p) l) (Rotation.rot R)
    (rotate-closed p (Rotation.c R) (Rotation.d R) cl (subst (λ l → _ ∈ₗ vertices p l) (Rotation.split R) m))

  -- Conversely.
  rot-out : ∀ p {x} → x ∈ₗ vertices (rot-start R p) (Rotation.D R ++ Rotation.U R) → x ∈ₗ vertices p (edges P)
  rot-out p {x} m = subst (λ l → x ∈ₗ vertices p l) (sym (Rotation.split R))
    (subst (λ q → x ∈ₗ vertices q (Rotation.c R ++ Rotation.d R)) (back p)
      (rotate-closed (rot-start R p) (Rotation.d R) (Rotation.c R) cl′
        (subst (λ l → x ∈ₗ vertices (rot-start R p) l) (sym (Rotation.rot R)) m)))

module _ {n : ℕ} {pts : Fin n → Point} (M : PlanarModelNE pts) {Y : Subset n} (ne : Nonempty Y)
  {u : Vec} (R : Rotation (PlanarModelNE.poly M Y) u) where

  whole-⊆ : ∀ {x} → Conv (sites pts Y) x →
    Conv (∈L (vertices (rot-start R (PlanarModelNE.base M Y)) (Rotation.D R ++ Rotation.U R))) x
  whole-⊆ c = conv-mono (rot-in R (PlanarModelNE.base M Y)) (PlanarModelNE.to M ne c)

  whole-⊇ : ∀ {p} → p ∈ₗ vertices (rot-start R (PlanarModelNE.base M Y)) (Rotation.D R ++ Rotation.U R) →
    Conv (sites pts Y) p
  whole-⊇ m = PlanarModelNE.from M ne (gen (rot-out R (PlanarModelNE.base M Y) m))

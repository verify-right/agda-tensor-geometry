{-# OPTIONS --safe --without-K #-}
-- The hull of the sites of Y is the hull of the vertices of any rotation of
-- the boundary walk of a polygon model of Y.
--
-- Data. A polygon model (Arithmetic.ClipWidthCut.PlanarModel) gives, for each
-- site set Y, a polygon `poly Y` with start `base Y` whose vertex hull is the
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

open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipWidthCut using (PlanarModel; sites)
open import Arithmetic.ConvexCalculus using (module Calc)
open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.PolygonPerimeter using (sumV; sumV-++)
open import Arithmetic.PolygonRotate using (rotate-closed)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; closed; vecSum; vertices)
open import Arithmetic.WalkTelescope using (QPlane)
open import Arithmetic.Zonogon using (∈L)
open import Data.Fin.Base using (Fin)
open import Data.Fin.Subset using (Subset)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using () renaming (_∈_ to _∈ₗ_)
open import Data.Nat.Base using (ℕ)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (0ℚ)
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

open Calc QPlane using (Conv; gen; conv-mono)

private
  vecSum≡sumV : ∀ E → vecSum E ≡ sumV E
  vecSum≡sumV [] = refl
  vecSum≡sumV (e ∷ es) = cong (λ v → add e v) (vecSum≡sumV es)

  add-comm : ∀ v w → add v w ≡ add w v
  add-comm (a , b) (c , d) = cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d)

  add-assoc : ∀ u v w → add (add u v) w ≡ add u (add v w)
  add-assoc (a , b) (c , d) (e , f) = cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)

  add-zero : ∀ p → add p (0ℚ , 0ℚ) ≡ p
  add-zero (a , b) = cong₂ _,_ (Q.+-identityʳ a) (Q.+-identityʳ b)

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
      (trans (cong (add p) (trans (sym (sumV-++ (Rotation.c R) (Rotation.d R))) cl)) (add-zero p))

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

module _ {n : ℕ} {pts : Fin n → Point} (M : PlanarModel pts) (Y : Subset n)
  {u : Vec} (R : Rotation (PlanarModel.poly M Y) u) where

  whole-⊆ : ∀ {x} → Conv (sites pts Y) x →
    Conv (∈L (vertices (rot-start R (PlanarModel.base M Y)) (Rotation.D R ++ Rotation.U R))) x
  whole-⊆ c = conv-mono (rot-in R (PlanarModel.base M Y)) (PlanarModel.to M c)

  whole-⊇ : ∀ {p} → p ∈ₗ vertices (rot-start R (PlanarModel.base M Y)) (Rotation.D R ++ Rotation.U R) →
    Conv (sites pts Y) p
  whole-⊇ m = PlanarModel.from M (gen (rot-out R (PlanarModel.base M Y) m))

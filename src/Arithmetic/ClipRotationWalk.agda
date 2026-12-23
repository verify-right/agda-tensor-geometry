{-# OPTIONS --safe --without-K #-}
-- The closed walk of a rotation of a polygon, for any rotation.
--
-- Let R be a `Rotation` of the polygon P in direction u
-- (Arithmetic.ClipRotate): edges P ≡ c ++ d and d ++ c ≡ D ++ U. For a base
-- point p of the walk along edges P put start p = p + Σc.
--
--   rotated-walk       D ++ U is a closed walk from start p;
--   vertices-rotated   x ∈ vertices p (edges P)  ⇔  x ∈ vertices (start p) (D ++ U);
--   per-rotated        Per (D ++ U) po  ⇒  Per (edges P) po.
--
-- Arithmetic.ClipPolygon proves the first and the second (⇒) for the rotation
-- `rotation P u` only; here R is arbitrary, in particular the rotation of a
-- `TOrderedRotation` (Arithmetic.ClipRotateSorted).
module Arithmetic.ClipRotationWalk where

open import Arithmetic.ClipExit using (Walk)
open import Arithmetic.ClipPolygon using (per-rotate)
open import Arithmetic.ClipRotate using (Rotation)
open import Arithmetic.ClipWalk using (walk-total)
open import Arithmetic.ConvexSplit using (Point; add)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.PolygonPerimeter using (Per; sumV; sumV-++)
open import Arithmetic.PolygonRotate using (rotate-closed)
open import Arithmetic.ProjectionChain using (Vec; Polygon; edges; closed; vecSum; vertices)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (0ℚ)
import Data.Rational.Properties as Q
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

private
  vecSum≡sumV : ∀ E → vecSum E ≡ sumV E
  vecSum≡sumV [] = refl
  vecSum≡sumV (e ∷ es) = cong (add e) (vecSum≡sumV es)

  add-comm : ∀ v w → add v w ≡ add w v
  add-comm (a , b) (c , d) = cong₂ _,_ (Q.+-comm a c) (Q.+-comm b d)

  add-zero : ∀ p → add p (0ℚ , 0ℚ) ≡ p
  add-zero (a , b) = cong₂ _,_ (Q.+-identityʳ a) (Q.+-identityʳ b)

  add-assoc : ∀ u v w → add (add u v) w ≡ add u (add v w)
  add-assoc (a , b) (c , d) (e , f) = cong₂ _,_ (Q.+-assoc a c e) (Q.+-assoc b d f)

module _ {P : Polygon} {u : Vec} (R : Rotation P u) where
  private
    module R = Rotation R

  -- Σc + Σd = 0.
  closed-cd : sumV (R.c ++ R.d) ≡ (0ℚ , 0ℚ)
  closed-cd = trans (cong sumV (sym R.split)) (trans (sym (vecSum≡sumV (edges P))) (closed P))

  -- The walk D ++ U is closed.
  rotated-closed : sumV (R.D ++ R.U) ≡ (0ℚ , 0ℚ)
  rotated-closed = trans (cong sumV (sym R.rot))
    (trans (sumV-++ R.d R.c)
      (trans (add-comm (sumV R.d) (sumV R.c))
        (trans (sym (sumV-++ R.c R.d)) closed-cd)))

  start : Point → Point
  start p = add p (sumV R.c)

  rotated-walk : ∀ p → Walk (start p) (R.D ++ R.U) (start p)
  rotated-walk p = subst (Walk (start p) _) (trans (cong (add (start p)) rotated-closed) (add-zero (start p)))
    (walk-total (start p) _)

  vertices-rotated : ∀ p {x} → x ∈ vertices p (edges P) → x ∈ vertices (start p) (R.D ++ R.U)
  vertices-rotated p m = subst (λ l → _ ∈ vertices (start p) l) R.rot
    (rotate-closed p R.c R.d closed-cd (subst (λ l → _ ∈ vertices p l) R.split m))

  -- Rotating back leads to the base point.
  back : ∀ p → add (start p) (sumV R.d) ≡ p
  back p = trans (add-assoc p (sumV R.c) (sumV R.d))
    (trans (cong (add p) (trans (sym (sumV-++ R.c R.d)) closed-cd)) (add-zero p))

  vertices-rotated⁻ : ∀ p {x} → x ∈ vertices (start p) (R.D ++ R.U) → x ∈ vertices p (edges P)
  vertices-rotated⁻ p {x} m = subst (λ l → x ∈ vertices p l) (sym R.split)
    (subst (λ z → x ∈ vertices z (R.c ++ R.d)) (back p)
      (rotate-closed (start p) R.d R.c
        (trans (sumV-++ R.d R.c) (trans (add-comm (sumV R.d) (sumV R.c)) (trans (sym (sumV-++ R.c R.d)) closed-cd)))
        (subst (λ l → x ∈ vertices (start p) l) (sym R.rot) m)))

  module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) where
    per-rotated : ∀ {po} → Per G L (R.D ++ R.U) po → Per G L (edges P) po
    per-rotated {po} h = subst (λ l → Per G L l po) (sym R.split)
      (per-rotate G L {xs = R.d} {ys = R.c} (subst (λ l → Per G L l po) (sym R.rot) h))

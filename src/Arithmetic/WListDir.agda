{-# OPTIONS --safe --without-K #-}
-- For a weighted-absolute-form length cab D (Arithmetic.WeightedAbsLength), the width of
-- the hull polygon equals the directional width:
--
--   wL A ≡ wDir D A     (every list A),
--
-- by Arithmetic.ZonogonWidth.wDir-vertices (wDir of the polygon's vertices is ½ Σ cab D e)
-- and hull invariance of wDir. Hence `wL` inherits every law of wDir, in particular the
-- submodularity `wDir-sub`, so the one-point submodularity `PairL` of
-- Arithmetic.WListPair holds, and so does `ListPrice wL`.
-- For ℓ¹ and ℓ^∞ see `PairL-ℓ¹`, `PairL-ℓ∞`, `ListPrice-ℓ¹`, `ListPrice-ℓ∞`.
open import Arithmetic.DirectionalWidth using (Weights; NonNeg)
module Arithmetic.WListDir (D : Weights) (nd : NonNeg D) where

open import Arithmetic.ConvexSplit using (Point)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Arithmetic.DirectionalWidth using (wDir; wDir-hull; wDir-sub; wDir-[]; wDir-add)
open import Arithmetic.Halving using (ℚ-distrib)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon)
open import Arithmetic.OrderedGroup using (ℚ-group; ℚ-scaling)
open import Arithmetic.ListPrice ℚ-group using (ListPrice)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.PolygonWidth using (width)
open import Arithmetic.ProjectionChain using (edges; vertices)
open import Arithmetic.WeightedAbsLength using (cabLaws; cab-homogeneous)
open import Arithmetic.ZonogonWidth using (cab; sumL; wDir-vertices)
import Arithmetic.DiminishingFromPair ℚ-group as DP
import Arithmetic.WListPair ℚ-group (cabLaws nd) ℚ-scaling ℚ-distrib (cab-homogeneous nd) (cab D) (λ e → refl) as WPair
import Arithmetic.WListPrice ℚ-group (cabLaws nd) ℚ-scaling ℚ-distrib (cab-homogeneous nd) (cab D) (λ e → refl) as WP
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_)
open import Data.Rational.Base using (ℚ)
import Data.Rational.Base as R
open import Data.Rational.Base using (_+_; _≤_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (inj₁; inj₂)
import Arithmetic.PolygonWidth as PWm

private
  L = cabLaws nd

  -- The perimeter sum of Arithmetic.PolygonWidth is the sum of the edge costs.
  perF≡sumL : ∀ es → PWm.perF ℚ-group L ℚ-scaling ℚ-distrib (cab D) (λ e → refl) es ≡ sumL (map (cab D) es)
  perF≡sumL [] = refl
  perF≡sumL (e ∷ es) = cong (cab D e +_) (perF≡sumL es)

  -- The vertex hull of a hull representation has the hull of the list.
  to-hull : ∀ {A} (r : HullRep A) {y} → InHull A y → InHull (vertices (HullRep.base r) (edges (HullRep.poly r))) y
  to-hull r h = conv→hull (HullRep.to r (hull→conv h))
  from-hull : ∀ {A} (r : HullRep A) {y} → InHull (vertices (HullRep.base r) (edges (HullRep.poly r))) y → InHull A y
  from-hull r h = conv→hull (HullRep.from r (hull→conv h))

-- The hull-polygon width equals the directional width.
wL≡wDir : ∀ A → WP.wL A ≡ wDir D A
wL≡wDir [] = sym (wDir-[] D)
wL≡wDir (x ∷ xs) = trans (cong (R._*_ (R.½)) (perF≡sumL (edges P)))
  (trans (sym (wDir-vertices D P (HullRep.base r))) (wDir-hull D (from-hull r) (to-hull r)))
  where
  r = hullPolygon x xs
  P = HullRep.poly r

private
  wDir-members : ∀ {A B} → (∀ {y} → y ∈ A → y ∈ B) → (∀ {y} → y ∈ B → y ∈ A) → wDir D A ≡ wDir D B
  wDir-members {A} {B} f g = wDir-hull D {A} {B} (hull-sub f) (hull-sub g)

  ++-⊆ : ∀ {x y : Point} {C : List Point} {p} → p ∈ (x ∷ y ∷ C) → p ∈ ((x ∷ C) ++ (y ∷ C))
  ++-⊆ {x} {y} {C} (here q) = ∈-++⁺ˡ {xs = x ∷ C} {ys = y ∷ C} (here q)
  ++-⊆ {x} {y} {C} (there (here q)) = ∈-++⁺ʳ (x ∷ C) {ys = y ∷ C} (here q)
  ++-⊆ {x} {y} {C} (there (there m)) = ∈-++⁺ˡ {xs = x ∷ C} {ys = y ∷ C} (there m)

  ++-⊇ : ∀ {x y : Point} {C : List Point} {p} → p ∈ ((x ∷ C) ++ (y ∷ C)) → p ∈ (x ∷ y ∷ C)
  ++-⊇ {x} {y} {C} m with ∈-++⁻ (x ∷ C) m
  ... | inj₁ (here q) = here q
  ... | inj₁ (there c) = there (there c)
  ... | inj₂ (here q) = there (here q)
  ... | inj₂ (there c) = there (there c)

-- Generic transfer: any w equal to wDir D satisfies Pair and AddPoint (w is kept abstract).
module Transfer (w : List Point → ℚ) (eq : ∀ A → w A ≡ wDir D A) where
  pair : ∀ {C : List Point} {x y b : Point} → b ∈ C → (w (x ∷ y ∷ C) + w C) ≤ (w (x ∷ C) + w (y ∷ C))
  pair {C} {x} {y} {b} b∈C = subst₂ _≤_ (sym EqL) (sym Rr) core
    where
    EqL : w (x ∷ y ∷ C) + w C ≡ wDir D ((x ∷ C) ++ (y ∷ C)) + wDir D C
    EqL = cong₂ _+_ (trans (eq (x ∷ y ∷ C)) (wDir-members {x ∷ y ∷ C} {(x ∷ C) ++ (y ∷ C)} ++-⊆ ++-⊇)) (eq C)
    Rr : w (x ∷ C) + w (y ∷ C) ≡ wDir D (x ∷ C) + wDir D (y ∷ C)
    Rr = cong₂ _+_ (eq (x ∷ C)) (eq (y ∷ C))
    core : (wDir D ((x ∷ C) ++ (y ∷ C)) + wDir D C) ≤ (wDir D (x ∷ C) + wDir D (y ∷ C))
    core = wDir-sub nd {A = x ∷ C} {B = y ∷ C} {I = C} {x = b} b∈C there there

  add : ∀ x A → w A ≤ w (x ∷ A)
  add x A = subst₂ _≤_ (sym (eq A)) (sym (eq (x ∷ A))) (wDir-add D nd x A)

PairL : WPair.PairL
PairL = Transfer.pair WP.wL wL≡wDir

AddPoint : WP.AddPoint
AddPoint = Transfer.add WP.wL wL≡wDir

ListPrice-wL : ListPrice WP.wL
ListPrice-wL = WPair.pairL→ListPrice AddPoint PairL

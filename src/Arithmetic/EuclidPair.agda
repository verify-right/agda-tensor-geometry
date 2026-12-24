{-# OPTIONS --safe --without-K #-}
-- One-point submodularity `Pair` of the hull-polygon width wL for a length ℓ, modulo a
-- calibration certificate.
--
-- Let ℓ be a length over the ordered domain K (e.g. the Euclidean length over Rad,
-- Arithmetic.OrderedDomainLength.Lengths) and D a list of rational directions u with
-- weights c ≥ 0 in K. D is calibrated on an edge e if  cabK D e = Σ c·ι|⟨u,e⟩| = ℓ e
-- (Arithmetic.WeightedAbsLengthK). The hull polygon P of a list A has
--
--   wL A = ½ Σ_{e∈edges P} ℓ e,     wDirK D A = ½ Σ_{e∈edges P} cabK D e     (wDirK-vertices),
--
-- so  wL A = wDirK D A  whenever D is calibrated on the edges of the hull polygon of A.
-- `EuclidCalibration C x y D` asks for this on the four lists C, x∷C, y∷C, x∷y∷C;
-- then `euclid-pair` follows from the submodularity `wDirK-sub` of the directional width.
--
-- Nothing here constructs a certificate: it is a finite family of linear identities in K
-- (examples/python/euclid_direction_weights.py searches for one with exact arithmetic).
-- ℓ is any length; the module is not specific to the Euclidean norm.
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
module Arithmetic.EuclidPair (K : OrderedDomain) (E : Embedding K)
  (L : LengthLaws (Lengths.group K E)) (H : Homogeneous (Lengths.group K E) L (Lengths.scaling K E))
  (ℓ : Point → OrderedDomain.Carrier K) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where

open import Algebra.Structures using (IsCommutativeRing)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.DirectionalWidth using (wid)
open import Arithmetic.DirectionalWidthK K E
open import Arithmetic.EdgeCutGeometry using (hull-sub)
open import Arithmetic.HullPolygon using (HullRep; hullPolygon)
open import Arithmetic.PlanarHull using (InHull)
open import Arithmetic.PlanarSeparationInstance using (hull→conv; conv→hull)
open import Arithmetic.ProjectionChain using (edges; vertices)
open import Arithmetic.PolygonWidthIdentity using (½)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst₂)
import Arithmetic.Halving
import Arithmetic.PolygonWidth as PWm
distribK : Arithmetic.Halving.DistribOverSum (Lengths.group K E) (Lengths.scaling K E)
distribK a u v = IsCommutativeRing.distribˡ (OrderedDomain.isCommutativeRing K) (Embedding.ι E a) u v

import Arithmetic.WListPrice (Lengths.group K E) L (Lengths.scaling K E) distribK H ℓ isℓ as WP

open OrderedDomain K
open Lemmas K
open Embedding E

-- D is calibrated on the edges of the hull polygon of A.
CalOn : WeightsK → List Point → Set
CalOn D [] = ⊤
CalOn D (x ∷ xs) = All (λ e → cabK D e ≡ ℓ e) (edges (HullRep.poly (hullPolygon x xs)))

-- Calibration for the four lists of one `Pair` instance.
record EuclidCalibration (C : List Point) (x y : Point) (D : WeightsK) : Set where
  field
    nonneg : NonNegK D
    cal-C : CalOn D C
    cal-xC : CalOn D (x ∷ C)
    cal-yC : CalOn D (y ∷ C)
    cal-xyC : CalOn D (x ∷ y ∷ C)

private
  perF≡sumK : ∀ D es → All (λ e → cabK D e ≡ ℓ e) es →
    PWm.perF (Lengths.group K E) L (Lengths.scaling K E) distribK ℓ isℓ es ≡ sumK (map (cabK D) es)
  perF≡sumK D [] [] = refl
  perF≡sumK D (e ∷ es) (c ∷ cs) = cong₂ _+_ (sym c) (perF≡sumK D es cs)

  to-hull : ∀ {A} (r : HullRep A) {y} → InHull A y → InHull (vertices (HullRep.base r) (edges (HullRep.poly r))) y
  to-hull r h = conv→hull (HullRep.to r (hull→conv h))
  from-hull : ∀ {A} (r : HullRep A) {y} → InHull (vertices (HullRep.base r) (edges (HullRep.poly r))) y → InHull A y
  from-hull r h = conv→hull (HullRep.from r (hull→conv h))

-- The hull-polygon width equals the directional width on a calibrated list.
wL≡wDirK : ∀ D → NonNegK D → ∀ A → CalOn D A → WP.wL A ≡ wDirK D A
wL≡wDirK D nd [] _ = sym (wDirK-[] D)
wL≡wDirK D nd (x ∷ xs) cal =
  trans (cong (ι ½ *_) (perF≡sumK D (edges P) cal))
  (trans (sym (wDirK-vertices D P (HullRep.base r))) (wDirK-hull D (from-hull r) (to-hull r)))
  where
  r = hullPolygon x xs
  P = HullRep.poly r

private
  wDirK-members : ∀ D {A B} → (∀ {y} → y ∈ A → y ∈ B) → (∀ {y} → y ∈ B → y ∈ A) → wDirK D A ≡ wDirK D B
  wDirK-members D f g = wDirK-hull D (hull-sub f) (hull-sub g)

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

  -- The four equations of a certificate, with wL kept abstract.
  eq-xyC : ∀ {C x y D} → EuclidCalibration C x y D → WP.wL (x ∷ y ∷ C) ≡ wDirK D ((x ∷ C) ++ (y ∷ C))
  eq-xyC {C} {x} {y} {D} c = trans (wL≡wDirK D nonneg (x ∷ y ∷ C) cal-xyC) (wDirK-members D ++-⊆ ++-⊇)
    where open EuclidCalibration c

-- Pair for wL on one instance, from a calibration certificate.
euclid-pair : ∀ {C x y D b} → EuclidCalibration C x y D → b ∈ C →
  (WP.wL (x ∷ y ∷ C) + WP.wL C) ≤ (WP.wL (x ∷ C) + WP.wL (y ∷ C))
euclid-pair {C} {x} {y} {D} {b} c b∈C = subst₂ _≤_ (sym EqL) (sym Rr) core
  where
  open EuclidCalibration c
  EqL : WP.wL (x ∷ y ∷ C) + WP.wL C ≡ wDirK D ((x ∷ C) ++ (y ∷ C)) + wDirK D C
  EqL = cong₂ _+_ (eq-xyC c) (wL≡wDirK D nonneg C cal-C)
  Rr : WP.wL (x ∷ C) + WP.wL (y ∷ C) ≡ wDirK D (x ∷ C) + wDirK D (y ∷ C)
  Rr = cong₂ _+_ (wL≡wDirK D nonneg (x ∷ C) cal-xC) (wL≡wDirK D nonneg (y ∷ C) cal-yC)
  core : (wDirK D ((x ∷ C) ++ (y ∷ C)) + wDirK D C) ≤ (wDirK D (x ∷ C) + wDirK D (y ∷ C))
  core = wDirK-sub nonneg {A = x ∷ C} {B = y ∷ C} {I = C} {x = b} b∈C there there

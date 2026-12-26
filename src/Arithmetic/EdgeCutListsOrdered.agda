{-# OPTIONS --safe --without-K #-}
-- Lemma A.10 over lists (Arithmetic.EdgeCutLists.Over.a10-edge′) with the node hypothesis `geom`
-- derived from price laws (Arithmetic.EdgeCutNodeHyp) instead of assumed.
--
-- The crossings are the ordered crossings of Arithmetic.EdgeCutCrossingsOrdered. Hypotheses (`Hyp″`):
--   A9         0 ≤ eL Z for nonempty Z (Eto, Lemma A.9);
--   prices     the Euclidean price laws (hull-geom, between-geom, price) on the universe of each list;
--   converse   `PriceConverseLaws`: the converse of between-geom;
--   edges      `CrossingEdge`: each crossing of a line with conv Z lies on a segment between points of Z.
-- No law of the form Conv (sites Z) (P z) → Hull Z z is assumed.
module Arithmetic.EdgeCutListsOrdered where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.EdgeCutCrossingsOrdered using (crossings-ordered)
open import Arithmetic.EdgeCutGeometry
open import Arithmetic.EdgeCutNodeHyp using (CrossingEdge; module Node)
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.Orientation using (orient)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PlanarHull using (InHull)
import Arithmetic.ListPrice
open import Data.Empty using (⊥)
open import Data.List.Base using (List; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ)
open import Data.Product.Base using (_,_; ∃)
open import Data.Rational.Base using (0ℚ; _<_)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module Over″ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δL : List Point → V) (P : Arithmetic.ListPrice.ListPrice G δL) where

  open Arithmetic.ListPrice.ListPrice P
  open Over G L S D H ℓ isℓ total δL P using (eL; _⊑_; module At; Hyp; a10-edge′)
  open Node G L S D H ℓ isℓ total δL P using (PriceConverseLaws; module PL; module Build)

  Edges : Set
  Edges = ∀ (p q : Point) {Z a b} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
    (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ) (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) →
    CrossingEdge Z (Crossings.E (crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q))

  -- NodeGeomHyp of the edge cut (Arithmetic.EdgeCutNodeHyp.Build.Fields.nodeGeomHyp).
  geomH : (∀ W → PL.EuclideanPriceLaws W) → (∀ W → PriceConverseLaws W) → Edges →
    ∀ (p q : Point) {Z a b} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
    (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ) (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) →
    let cr = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q in
    At.GeomHyp (Z ++ Crossings.E cr) (mk-cut cr a∈ a⁺ b∈ b⁻) (Crossings.x₁ cr) (Crossings.x₂ cr) refl
      (λ {x} m → ∈-++⁺ʳ Z m)
  geomH prices converse edges p q {Z} a∈ a⁺ b∈ b⁻ ip iq p≢q =
    Build.Fields.nodeGeomHyp p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
      (converse W) (edges p q a∈ a⁺ b∈ b⁻ ip iq p≢q) (prices W)
    where W = Z ++ Crossings.E (crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q)

  record Hyp″ : Set where
    field
      A9 : ∀ {Z x} → x ∈ Z → 0# ≤ eL Z
      prices : ∀ W → PL.EuclideanPriceLaws W
      converse : ∀ W → PriceConverseLaws W
      edges : Edges

  -- The ordered crossings are a choice of crossings as required by Arithmetic.EdgeCutLists.Over.Hyp.
  hyp : Hyp″ → Hyp
  hyp h = record
    { A9 = A9
    ; geom = λ p q {Z} a∈ a⁺ b∈ b⁻ ip iq p≢q →
        crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q , geomH prices converse edges p q a∈ a⁺ b∈ b⁻ ip iq p≢q
    }
    where open Hyp″ h

  -- Lemma A.10 for all lists: e(S) ≤ e(S′) for non-collinear S ⊆ conv S′.
  a10-edge″ : Hyp″ → ∀ {S S′} → NonCollinear S → S ⊑ S′ → eL S ≤ eL S′
  a10-edge″ h = a10-edge′ (hyp h)

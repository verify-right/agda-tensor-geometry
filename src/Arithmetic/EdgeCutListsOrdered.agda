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
open import Arithmetic.EdgeCutPositive using (positive-point)
import Arithmetic.EdgeCutChain as ECC
open import Arithmetic.EdgeCutLists using (module Over)
open import Arithmetic.HullHalfPlane using (hull-left)
open import Arithmetic.Orientation using (orient; orient-same₁)
open import Arithmetic.PlanarEdgeSeparation using (NonCollinear)
open import Arithmetic.PlanarHullEdges using (Supports)
open import Arithmetic.Halving using (DistribOverSum)
open import Arithmetic.LengthHomogeneity using (Homogeneous)
open import Arithmetic.LengthLaws using (LengthLaws)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PlanarHull using (InHull; hull-point)
open import Arithmetic.PointCutTree using (PCut; Y⁺; Y⁻; ∈-part)
import Arithmetic.ListPrice
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_; find)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.Any using (Any; any?; here; there)
open import Data.List.Relation.Unary.All.Properties using (¬Any⇒All¬)
import Data.List.Relation.Unary.All as All
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Rational.Base using (ℚ; 0ℚ; _<_) renaming (_≤_ to _≤ℚ_)
import Data.Rational.Properties as Q
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Level using () renaming (zero to lzero)
open import Relation.Nullary.Decidable using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)

module Over″ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G) (S : Scaling G)
  (D : DistribOverSum G S) (H : Homogeneous G L S)
  (ℓ : Point → OrderedAbelianGroup.Carrier G) (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e))
  (total : ∀ v → ∃ λ a → LengthLaws.IsLen L v a)
  (let open OrderedAbelianGroup G renaming (Carrier to V))
  (δL : List Point → V) (P : Arithmetic.ListPrice.ListPrice G δL) where

  open Arithmetic.ListPrice.ListPrice P
  open Over G L S D H ℓ isℓ total δL P using (eL; _⊑_; module At; eL-hull; eL-point; eL-hull-invariant)
  open Node G L S D H ℓ isℓ total δL P using (PriceConverseLaws; module PL; module Build)

  private
    module EC = ECC G
    Ok : List Point → Set
    Ok _ = ⊤

  record Hyp″ : Set where
    field
      A9 : ∀ {Z x} → x ∈ Z → 0# ≤ eL Z
      prices : ∀ W → PL.EuclideanPriceLaws W
      converse : ∀ W → PriceConverseLaws W
      edges : ∀ (p q : Point) {Z a b} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
        (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ) (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) →
        CrossingEdge Z (Crossings.E (crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q))

  module _ (h : Hyp″) where
    open Hyp″ h

    -- NodeGeomHyp of the edge cut (Arithmetic.EdgeCutNodeHyp.Build.Fields.nodeGeomHyp).
    geomH : ∀ (p q : Point) {Z a b} (a∈ : a ∈ Z) (a⁺ : 0ℚ < orient p q a)
      (b∈ : b ∈ Z) (b⁻ : orient p q b < 0ℚ) (ip : InHull Z p) (iq : InHull Z q) (p≢q : p ≡ q → ⊥) →
      let cr = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q in
      At.GeomHyp (Z ++ Crossings.E cr) (mk-cut cr a∈ a⁺ b∈ b⁻) (Crossings.x₁ cr) (Crossings.x₂ cr) refl
        (λ {x} m → ∈-++⁺ʳ Z m)
    geomH p q {Z} a∈ a⁺ b∈ b⁻ ip iq p≢q = Build.Fields.nodeGeomHyp p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
      (converse W) (edges p q a∈ a⁺ b∈ b⁻ ip iq p≢q) (prices W)
      where W = Z ++ Crossings.E (crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q)

    -- No point of Z beyond the line: the cut is trivial (Z⁺ = Z, Z⁻ = [p]).
    vacuous : ∀ {S Z p q} → (∀ {z} → z ∈ Z → 0ℚ ≤ℚ orient p q z) → S ⊑ Z → EC.EdgeCut eL Ok S Z p q
    vacuous {S} {Z} {p} {q} allnn SZ = record
      { Z⁺ = Z
      ; Z⁻ = p ∷ []
      ; keeps = SZ
      ; inside = λ x → x
      ; side = hull-left p q allnn
      ; split = ≤-trans (≤-reflexive (cong (eL Z +_) (eL-point p))) (≤-reflexive (+-identityʳ (eL Z)))
      ; nonneg = ≤-reflexive (sym (eL-point p))
      ; ok⁺ = tt
      }

    -- Some point b of Z strictly beyond the line.
    cutting : ∀ {S Z p q b} → NonCollinear S → p ∈ S → q ∈ S → Supports S p q → S ⊑ Z →
      b ∈ Z → orient p q b < 0ℚ → EC.EdgeCut eL Ok S Z p q
    cutting {S} {Z} {p} {q} {b} nc p∈S q∈S sup SZ b∈ b⁻ = decide (any? (λ z → 0ℚ Q.<? orient p q z) Z)
      where
      p≢q : p ≡ q → ⊥
      p≢q refl = Q.<-irrefl (orient-same₁ p b) b⁻

      decide : Dec (Any (λ z → 0ℚ < orient p q z) Z) → EC.EdgeCut eL Ok S Z p q
      decide (no ¬pos) = ⊥-elim (positive-point nc sup p≢q (λ m → SZ (hull-point m))
        (λ {z} m → Q.≮⇒≥ (All.lookup (¬Any⇒All¬ Z ¬pos) m)))
      decide (yes pos) = go (find pos)
        where
        go : (∃ λ a → a ∈ Z × 0ℚ < orient p q a) → EC.EdgeCut eL Ok S Z p q
        go (a , a∈ , a⁺) = build
          where
          ip = SZ (hull-point p∈S)
          iq = SZ (hull-point q∈S)
          cr = crossings-ordered p q Z a∈ a⁺ b∈ b⁻ ip iq p≢q
          open Crossings cr using (x₁; x₂; on₁; on₂; in₁; in₂; half) renaming (E to E′)
          c = mk-cut cr a∈ a⁺ b∈ b⁻
          sideE : ∀ {y} → y ∈ E′ → 0ℚ ≤ℚ orient p q y
          sideE (here refl) = Q.≤-reflexive (sym on₁)
          sideE (there (here refl)) = Q.≤-reflexive (sym on₂)
          hullE : ∀ {y} → y ∈ E′ → InHull Z y
          hullE (here refl) = in₁
          hullE (there (here refl)) = in₂
          hullL : ∀ {y} → y ∈ (Z ++ E′) → InHull Z y
          hullL {y} m = from (∈-++⁻ Z m)
            where from : y ∈ Z ⊎ y ∈ E′ → InHull Z y
                  from (inj₁ z) = hull-point z
                  from (inj₂ e′) = hullE e′
          eq : eL (Z ++ E′) ≡ eL Z
          eq = eL-hull (hull-trans hullL) (hull-sub ∈-++⁺ˡ)
          build : EC.EdgeCut eL Ok S Z p q
          build = record
            { Z⁺ = Y⁺ c
            ; Z⁻ = Y⁻ c
            ; keeps = λ {x} hx → half (hull-sub ∈-++⁺ˡ (SZ hx)) (hull-left p q sup hx)
            ; inside = Cut.inside-⁺ p q {Z} {Z ++ E′} {E′} hullL hullE
            ; side = Cut.side-⁺ p q {Z ++ E′} {E′} sideE
            ; split = ≤-trans (At.split (Z ++ E′) c x₁ x₂ refl (λ {x} m → ∈-++⁺ʳ Z m)
                (geomH p q a∈ a⁺ b∈ b⁻ ip iq p≢q)) (≤-reflexive eq)
            ; nonneg = A9 (∈-++⁺ˡ (∈-part (PCut.b∈ c) (PCut.b⁻ c)))
            ; ok⁺ = tt
            }

    -- The cutter of a non-collinear S.
    edge-cutter : ∀ {S} → NonCollinear S → EC.EdgeCutter eL Ok S
    edge-cutter {S} nc {Z} {p} {q} _ p∈ q∈ sup SZ = dispatch (any? (λ z → orient p q z Q.<? 0ℚ) Z)
      where
      dispatch : Dec (Any (λ z → orient p q z < 0ℚ) Z) → EC.EdgeCut eL Ok S Z p q
      dispatch (yes neg) = go (find neg)
        where go : (∃ λ b → b ∈ Z × orient p q b < 0ℚ) → EC.EdgeCut eL Ok S Z p q
              go (b , b∈ , b⁻) = cutting nc p∈ q∈ sup SZ b∈ b⁻
      dispatch (no ¬neg) = vacuous (λ {z} m → Q.≮⇒≥ (All.lookup (¬Any⇒All¬ Z ¬neg) m)) SZ

    -- Lemma A.10 for all lists: e(S) ≤ e(S′) for non-collinear S ⊆ conv S′.
    a10-edge″ : ∀ {S S′} → NonCollinear S → S ⊑ S′ → eL S ≤ eL S′
    a10-edge″ nc sS = EC.edge-trace eL Ok nc (edge-cutter nc) eL-hull-invariant tt tt sS

{-# OPTIONS --safe --without-K #-}
-- R27 for polygons: the width W = (1/2) ⊙ perimeter is a `BodySetoid`.
--
-- Parameters: length laws L over G, a scaling S distributing over the group
-- sum (D), and a total length function ℓ with IsLen e (ℓ e). Then
--
--   polygonBodies   BodySetoid G L  on Polygon, with ≈ = permutation of edges,
--                   all fields proved (PolygonBody, PolygonSum)
--   R27-polygon     W K = (1/2) ⊙ p whenever Per (edges K) p
--
-- R27-polygon is the formal instance of Arithmetic.WidthCharSetoid.R27. Since
-- W is defined as half the perimeter, the conclusion itself holds by
-- definition; what the instance verifies is that W satisfies every hypothesis
-- of the characterisation. A convex body is determined by its hull, and the
-- hull-level statements (vertex hull of A ⊞ B equals conv A + conv B, and W
-- unchanged when the polygon representing a hull changes) are not proved here.
module Arithmetic.PolygonWidth where

open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.Halving using (DistribOverSum; halve)
open import Arithmetic.LengthLaws
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup; Scaling)
open import Arithmetic.PolygonBody
open import Arithmetic.PolygonPerimeter using (Per; per-unique; module Width)
open import Arithmetic.PolygonSum
open import Arithmetic.ProjectionChain using (Polygon; edges; Upper; Vec)
open import Arithmetic.WidthCharSetoid using (BodySetoid)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym)
open import Data.Rational.Base using (ℚ; 0ℚ)
import Data.Rational.Base as R
open import Data.Sum.Base using (inj₁; inj₂)
open import Level using () renaming (zero to lzero)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; cong; cong₂; subst) renaming (trans to ≡-trans)

module _ (G : OrderedAbelianGroup lzero lzero) (L : LengthLaws G)
         (S : Scaling G) (D : DistribOverSum G S)
         (ℓ : Point → OrderedAbelianGroup.Carrier G)
         (isℓ : ∀ e → LengthLaws.IsLen L e (ℓ e)) where
  open OrderedAbelianGroup G renaming (_+_ to _⊹_; _≤_ to _≤G_)
  open LengthLaws L using (IsLen; len-unique; len-neg; len-zero)
  open Scaling S
  open Width G L S D using (W; segment-Per; segment-W)

  perF : List Vec → Carrier
  perF []       = 0#
  perF (e ∷ es) = ℓ e ⊹ perF es

  perF-Per : ∀ es → Per G L es (perF es)
  perF-Per []       = Per.nil
  perF-Per (e ∷ es) = Per.cons (isℓ e) (perF-Per es)

  per-map-neg : ∀ {es p} → Per G L es p → Per G L (map neg es) p
  per-map-neg Per.nil = Per.nil
  per-map-neg (Per.cons l r) = Per.cons (len-neg l) (per-map-neg r)

  width : Polygon → Carrier
  width P = W (perF (edges P))

  perF-cong : ∀ {A B} → edges A ↭ edges B → perF (edges A) ≡ perF (edges B)
  perF-cong {A} {B} r = per-unique G L (per-perm G L r (perF-Per (edges A))) (perF-Per (edges B))

  perF-⊞ : ∀ A B → perF (edges (A ⊞ B)) ≡ perF (edges A) ⊹ perF (edges B)
  perF-⊞ A B = per-unique G L (perF-Per (edges (A ⊞ B))) (per-⊞ G L {A} {B} (perF-Per (edges A)) (perF-Per (edges B)))

  perF-negP : ∀ P → perF (edges (negP P)) ≡ perF (edges P)
  perF-negP P = per-unique G L (perF-Per (edges (negP P)))
    (per-perm G L (↭-sym (edges-negP P)) (per-map-neg (perF-Per (edges P))))

  W-null : W 0# ≡ 0#
  W-null = sym (halve G S D (+-identityˡ 0#))

  segment-width : ∀ {e a} → IsLen e a → width (seg e) ≡ a
  segment-width {e} {a} l with classify e
  ... | inj₁ ue = ≡-trans (cong W (cong₂ _⊹_ (len-unique (isℓ e) l)
        (cong₂ _⊹_ (len-unique (isℓ (neg e)) (len-neg l)) refl))) (segment-W l)
  ... | inj₂ (inj₁ un) = ≡-trans (cong W (cong₂ _⊹_ (len-unique (isℓ (neg e)) (len-neg l))
        (cong₂ _⊹_ (len-unique (isℓ (neg (neg e))) (len-neg (len-neg l))) refl))) (segment-W l)
  ... | inj₂ (inj₂ z) = ≡-trans W-null (sym (≡-trans (len-unique (subst (λ v → IsLen v a) z l) len-zero) refl))

  polygonBodies : BodySetoid G L
  polygonBodies = record
    { Body = Polygon
    ; _≈_ = λ (A B : Polygon) → edges A ↭ edges B
    ; _⊕_ = _⊞_
    ; ⊖_ = negP
    ; pt = nullP
    ; seg = seg
    ; W = width
    ; W-cong = λ {A B} r → cong W (perF-cong {A} {B} r)
    ; additive = λ (A B : Polygon) → ≡-trans (cong W (perF-⊞ A B)) (D R.½ (perF (edges A)) (perF (edges B)))
    ; reflect = λ (K : Polygon) → cong W (perF-negP K)
    ; point = W-null
    ; segment = segment-width
    }

  Z-agree : ∀ es → BodySetoid.Z polygonBodies es ≡ Z es
  Z-agree []       = refl
  Z-agree (e ∷ es) = cong (seg e ⊞_) (Z-agree es)

  -- R27 for polygons (instance of WidthCharSetoid.R27 with the zonogon
  -- identity on edge lists).
  R27-polygon : ∀ K {p} → Per G L (edges K) p → width K ≡ R.½ ⊙ p
  R27-polygon K {p} P = BodySetoid.R27 polygonBodies S D {K} {edges K} {p}
    (subst (λ Q → edges (K ⊞ negP K) ↭ edges Q) (sym (Z-agree (edges K))) (zonogon-edges K)) P

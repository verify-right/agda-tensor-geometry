{-# OPTIONS --safe --without-K #-}
-- Perimeter comparison of polygons in a tower chosen after the fact.
--
-- `PerStep Q P N`: whenever the vectors N have lengths in an ordered domain K
-- with an embedding of ℚ (Arithmetic.OrderedDomainLength), the perimeters of
-- Q and P exist in K and Per Q ≤ Per P. The list N is independent of K, so
-- steps compose by concatenating their lists, and one tower
-- (Arithmetic.FiniteLengthTower) serves a whole chain of steps.
--
--   per-step-refl    PerStep P P (edges P)
--   per-step-trans   PerStep R Q N₁ → PerStep Q P N₂ → PerStep R P (N₁ ++ N₂)
--
-- The composition uses uniqueness of the perimeter of Q (`per-unique`).
module Arithmetic.PerStep where

open import Arithmetic.ClipPerimeter using (Has; per-total-rel)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.PolygonPerimeter using (Per; per-unique)
open import Arithmetic.ProjectionChain using (Polygon; edges)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties as All
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

PerStep : Polygon → Polygon → List Point → Set₁
PerStep Q P N = ∀ (K : OrderedDomain) (E : Embedding K) →
  All (Has (Lengths.group K E) (Lengths.lengths K E)) N →
  ∃ λ pq → ∃ λ pp → Per (Lengths.group K E) (Lengths.lengths K E) (edges Q) pq ×
    Per (Lengths.group K E) (Lengths.lengths K E) (edges P) pp ×
    OrderedAbelianGroup._≤_ (Lengths.group K E) pq pp

per-step-refl : ∀ P → PerStep P P (edges P)
per-step-refl P K E hs with per-total-rel (Lengths.group K E) (Lengths.lengths K E) hs
... | p , r = p , p , r , r , OrderedAbelianGroup.≤-reflexive (Lengths.group K E) refl

per-step-trans : ∀ {R Q P N₁ N₂} → PerStep R Q N₁ → PerStep Q P N₂ → PerStep R P (N₁ ++ N₂)
per-step-trans {N₁ = N₁} s₁ s₂ K E hs with All.++⁻ N₁ hs
... | h₁ , h₂ with s₁ K E h₁ | s₂ K E h₂
... | pr , pq , Pr , Pq , le₁ | pq′ , pp , Pq′ , Pp , le₂ =
  pr , pp , Pr , Pp ,
  OrderedAbelianGroup.≤-trans (Lengths.group K E) le₁
    (subst (λ z → OrderedAbelianGroup._≤_ (Lengths.group K E) z pp) (sym eq) le₂)
  where
  eq : pq ≡ pq′
  eq = per-unique (Lengths.group K E) (Lengths.lengths K E) Pq Pq′

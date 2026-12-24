{-# OPTIONS --safe --without-K #-}
-- Perimeter comparison of polygons in a length structure chosen after the fact.
--
-- `PerStep Q P N`: for every length structure Λ (Arithmetic.LenStr) in which the
-- vectors N have lengths, the perimeters of Q and P exist and Per Q ≤ Per P. The list N is independent of Λ, so
-- steps compose by concatenating their lists, and one length structure
-- (for example a tower of Arithmetic.FiniteLengthTower) serves a whole chain of steps.
--
--   per-step-refl    PerStep P P (edges P)
--   per-step-trans   PerStep R Q N₁ → PerStep Q P N₂ → PerStep R P (N₁ ++ N₂)
--
-- The composition uses uniqueness of the perimeter of Q (`per-unique`).
module Arithmetic.PerStep where

open import Arithmetic.ClipPerimeter using (Has; per-total-rel)
open import Arithmetic.ConvexSplit using (Point)
open import Arithmetic.LenStr using (LenStr)
open import Arithmetic.OrderedGroup using (OrderedAbelianGroup)
open import Arithmetic.PolygonPerimeter using (Per; per-unique)
open import Arithmetic.ProjectionChain using (Polygon; edges)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All.Properties as All
open import Data.Product.Base using (∃; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; subst)

PerStep : Polygon → Polygon → List Point → Set₁
PerStep Q P N = ∀ (Λ : LenStr) →
  All (Has (LenStr.G Λ) (LenStr.L Λ)) N →
  ∃ λ pq → ∃ λ pp → Per (LenStr.G Λ) (LenStr.L Λ) (edges Q) pq ×
    Per (LenStr.G Λ) (LenStr.L Λ) (edges P) pp ×
    OrderedAbelianGroup._≤_ (LenStr.G Λ) pq pp

per-step-refl : ∀ P → PerStep P P (edges P)
per-step-refl P Λ hs with per-total-rel (LenStr.G Λ) (LenStr.L Λ) hs
... | p , r = p , p , r , r , OrderedAbelianGroup.≤-reflexive (LenStr.G Λ) refl

per-step-trans : ∀ {R Q P N₁ N₂} → PerStep R Q N₁ → PerStep Q P N₂ → PerStep R P (N₁ ++ N₂)
per-step-trans {N₁ = N₁} s₁ s₂ Λ hs with All.++⁻ N₁ hs
... | h₁ , h₂ with s₁ Λ h₁ | s₂ Λ h₂
... | pr , pq , Pr , Pq , le₁ | pq′ , pp , Pq′ , Pp , le₂ =
  pr , pp , Pr , Pp ,
  OrderedAbelianGroup.≤-trans (LenStr.G Λ) le₁
    (subst (λ z → OrderedAbelianGroup._≤_ (LenStr.G Λ) z pp) (sym eq) le₂)
  where
  eq : pq ≡ pq′
  eq = per-unique (LenStr.G Λ) (LenStr.L Λ) Pq Pq′

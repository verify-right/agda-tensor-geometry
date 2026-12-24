{-# OPTIONS --safe --without-K #-}
-- The half perimeter of a rational hull inside the hexagon of Arithmetic.FarPointHexagon.
--
-- Eto, The Integers We Thought We Knew, Lemma A.6(d):
-- https://hexagonmath.org/pdf/2612.04265v1#page=44
--
-- In an ordered domain K with the lengths of all vectors, `Arithmetic.ClipChain.per-mono`
-- (through `Arithmetic.A10Finite.permono-for`) bounds the perimeter of a non-collinear rational
-- polygon whose vertices lie in the hull of the hexagon by the perimeter of the hexagon,
-- `Arithmetic.FarPointHexagonPer.hexagon-per`. This module states the bound for an arbitrary
-- `Measured` hull and arbitrary K, so that the list `needed` is never evaluated.
open import Arithmetic.A10Finite using (RatHull; Measured; PerMonoFor; needed; permono-for; poly; start; sites; noncol)
open import Arithmetic.A10Trace using (module LimitStep)
open import Arithmetic.ClipStep using (Hull)
open import Arithmetic.FarPointHexagon using (hexagon; SW)
open import Arithmetic.FarPointHexagonPer using (hexagon-per)
open import Arithmetic.OrderedDomain using (OrderedDomain)
open import Arithmetic.OrderedDomainLength using (Embedding; module Lengths)
open import Arithmetic.ProjectionChain using (Vec)
import Data.List.Relation.Unary.All as All
open import Data.List.Base using (List)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _,_)
open import Data.Rational.Base as ℚ using (ℚ; 0ℚ) renaming (_<_ to _<ℚ_)
open import Relation.Binary.PropositionalEquality using (sym; subst)
open import Arithmetic.ClipPerimeter using (Has)

module Arithmetic.HexagonHalfPerimeter (K : OrderedDomain) (E : Embedding K)
  (total : ∀ v → Σ (OrderedDomain.Carrier K) (Lengths.IsLenK K E v)) where

private
  module KD = OrderedDomain K
  open Embedding E using (ι)
  open LimitStep K E using (double-≤)

hexagon-half : ∀ (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) (t : ℚ) (ρ<t : ρ <ℚ t) {a} → Lengths.IsLenK K E (t ℚ.- ρ , ρ) a →
  ∀ {Z : List Vec} (R : RatHull Z) (B : Measured K E R) →
  (∀ {z} → z ∈ Z → Hull (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t) z) →
  KD._≤_ (Measured.W B) (KD._+_ (ι (ρ ℚ.+ ρ)) (KD._+_ a a))
hexagon-half cx cy ρ 0<ρ t ρ<t {a} la {Z} R B inc = double-≤ {Measured.W B} {H} w+w
  where
  H : KD.Carrier
  H = KD._+_ (ι (ρ ℚ.+ ρ)) (KD._+_ a a)
  hs : All.All (Has (Lengths.group K E) (Lengths.lengths K E))
    (needed (poly R) (start R) (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t) (noncol R) (λ m → inc (sites R m)))
  hs = All.universal total _
  PM : PerMonoFor K E (poly R) (start R) (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t)
  PM = permono-for (poly R) (start R) (hexagon ρ t 0<ρ ρ<t) (SW cx cy ρ t 0<ρ ρ<t) (noncol R)
    (λ m → inc (sites R m)) K E hs
  pp≤ : KD._≤_ (Measured.pp B) (KD._+_ H H)
  pp≤ = PM (Measured.per B) (hexagon-per K E ρ t 0<ρ ρ<t la)
  w+w : KD._≤_ (KD._+_ (Measured.W B) (Measured.W B)) (KD._+_ H H)
  w+w = subst (λ q → KD._≤_ q (KD._+_ H H)) (sym (Measured.half B)) pp≤

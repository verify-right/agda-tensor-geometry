{-# OPTIONS --safe --without-K #-}
-- The one-dimensional price laws of Arithmetic.A10Collinear are inconsistent with a positive
-- price of a pair of points.
--
-- Eto, The Integers We Thought We Knew, Lemma A.10:
-- https://hexagonmath.org/pdf/2612.04265v1#page=45
--
-- `A10Collinear.Line.Cut Z Z′ Z⁻` asks for Z ⊆ Z′ ∪ Z⁻ on the line and w Z′ + w Z⁻ ≤ w Z. It does
-- not ask Z′ and Z⁻ to share a point, so Z = {p, q}, Z′ = {p}, Z⁻ = {q} is a cut with
-- p = (0, cy), q = (1, cy). The law `cut-sub` then gives price {p, q} ≤ price {p} + price {q}.
-- For a price with price {x} ≤ 0 this is price {p, q} ≤ 0, while the wire law of a pair
-- (Arithmetic.A10FlatOffline.Flat.PairWire, e {p, q} ≤ 0) gives |pq| = ι 1 ≤ price {p, q}.
-- Theorem `cut-sub⇒⊥`: the two bounds are contradictory (ι 1 > 0).
-- Both actual cuts of A10Collinear (S′ ⇒ S ∪ {R} ⇒ S) share the end point of S, so a `Cut` with a
-- common point (`Cut⁺`) is what the proof needs.
open import Arithmetic.OrderedDomain using (OrderedDomain; module Lemmas)
open import Arithmetic.OrderedDomainLength using (Embedding)
open import Data.Rational.Base using (ℚ; 0ℚ; 1ℚ) renaming (_<_ to _<ℚ_; _≤_ to _≤ℚ_)
module Arithmetic.PriceLaws1DCut (M : OrderedDomain) (EM : Embedding M) (cx cy ρ : ℚ) (0<ρ : 0ℚ <ℚ ρ) where

open import Arithmetic.A10Collinear using (module Line)
open import Arithmetic.A6toA10 using (module Assemble)
open import Arithmetic.ProjectionChain using (Vec)
open import Data.Empty using (⊥)
open import Data.List.Base using (_∷_; [])
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
import Data.Rational.Base as R
import Data.Rational.Properties as Q
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans)
open import Relation.Nullary.Decidable using (from-yes)

private
  module A = Assemble M EM cx cy ρ 0<ρ
  module Ln = Line M EM cx cy ρ 0<ρ
  open OrderedDomain M using (_≤_; _+_; 0#)
  open Lemmas M using (≤-trans; ≤-antisym; ≤-reflexive; +-identityˡ)
  open Embedding EM using (ι; ι-0; ι-1; ι-≤; ι-inj0)

  p q : Vec
  p = 0ℚ , cy
  q = 1ℚ , cy

  0≤1 : 0ℚ ≤ℚ 1ℚ
  0≤1 = from-yes (0ℚ Q.≤? 1ℚ)

  -- The cut {p, q} = {p} ∪ {q}.
  split : Ln.Cut (p ∷ q ∷ []) (p ∷ []) (q ∷ [])
  split = record
    { cover = λ { (here refl) → inj₁ (here refl) ; (there (here refl)) → inj₂ (here refl) }
    ; on-Z = λ { (here refl) → refl ; (there (here refl)) → refl }
    ; on-Z′ = λ { (here refl) → refl }
    ; on-Z⁻ = λ { (here refl) → refl }
    ; widths = from-yes ((0ℚ R.- 0ℚ R.+ (1ℚ R.- 1ℚ)) Q.≤? 1ℚ R.- 0ℚ) }

  1≢0 : 1ℚ ≡ 0ℚ → ⊥
  1≢0 ()

  ι1>0 : ι 1ℚ ≤ 0# → ⊥
  ι1>0 h = 1≢0 (ι-inj0 (≤-antisym h (≤-trans (≤-reflexive (sym ι-0)) (ι-≤ 0≤1))))


-- ι 1 ≤ price {p, q} contradicts cut-sub and price {x} ≤ 0.
cut-sub⇒⊥ : (P : A.Price) → Ln.PriceLaws1D P → (∀ x → A.Price.price P (x ∷ []) ≤ 0#) →
  ι 1ℚ ≤ A.Price.price P (p ∷ q ∷ []) → ⊥
cut-sub⇒⊥ P laws pt pw = ι1>0 (≤-trans pw (≤-trans (Ln.PriceLaws1D.cut-sub laws split)
  (≤-trans (OrderedDomain.+-mono-≤ M (pt p) (pt q)) (≤-reflexive (+-identityˡ 0#)))))

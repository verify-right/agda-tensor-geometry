{-# OPTIONS --safe --without-K #-}
-- Ultrametrics with values in any type with a relation ≤ and an operation ⊔, and their balls.
--
-- An ultrametric d satisfies d x x = 0, symmetry and d x z ≤ d x y ⊔ d y z. Call a set I of values an ideal if it
-- contains 0, contains every value below one of its elements, and is closed under ⊔. For every ideal I, the relation
-- d x y ∈ I is an equivalence (`balls`). Open balls (I = {v | v < t}, t > 0) and closed balls (I = {v | v ≤ t}) are
-- the usual cases. A larger ideal gives a coarser equivalence. No law of ≤ or ⊔ is assumed.
--
-- With values in a join-semilattice with least element 0 these are the pre-ultrametric spaces of C. Delhommé,
-- M. Miyakawa, M. Pouzet, H. Tatsumi, "Preservation of discrete structures. A metric point of view", arXiv:2004.05139.
-- `Function.Metric.Structures.IsGeneralMetric` of the standard library also requires that d x y = 0 implies x = y.
module Algebra.Ultrametric {v ℓ} {V : Set v} (_≤_ : V → V → Set ℓ) (_⊔_ : V → V → V) (0# : V) where

import Level as L
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst)
open import Relation.Binary.Structures using (IsEquivalence)

record Ultrametric {a} (A : Set a) : Set (a L.⊔ v L.⊔ ℓ) where
  field
    d : A → A → V
    d-self : ∀ x → d x x ≡ 0#
    d-sym : ∀ x y → d x y ≡ d y x
    strong : ∀ x y z → d x z ≤ (d x y ⊔ d y z)

record Ideal {i} (I : V → Set i) : Set (v L.⊔ ℓ L.⊔ i) where
  field
    zero : I 0#
    down : ∀ {x y} → x ≤ y → I y → I x
    join : ∀ {x y} → I x → I y → I (x ⊔ y)

balls : ∀ {a i} {A : Set a} {I : V → Set i} (U : Ultrametric A) → Ideal I →
  IsEquivalence (λ x y → I (Ultrametric.d U x y))
balls {I = I} U ideal = record
  { refl  = λ {x} → subst I (sym (d-self x)) zero
  ; sym   = λ {x} {y} → subst I (d-sym x y)
  ; trans = λ {x} {y} {z} h k → down (strong x y z) (join h k) }
  where open Ultrametric U ; open Ideal ideal

-- Pulling an ultrametric back along a map.
relabel : ∀ {a b} {A : Set a} {B : Set b} → (B → A) → Ultrametric A → Ultrametric B
relabel g U = record { d = λ x y → d (g x) (g y) ; d-self = λ x → d-self (g x)
  ; d-sym = λ x y → d-sym (g x) (g y) ; strong = λ x y z → strong (g x) (g y) (g z) }
  where open Ultrametric U

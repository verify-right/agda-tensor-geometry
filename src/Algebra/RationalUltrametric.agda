{-# OPTIONS --safe --without-K #-}
-- Rational merge times: ultrametrics with values in ℚ (≥ 0) give nested partitions.
-- d x x = 0, symmetry, d x z ≤ d x y ⊔ d y z. For t > 0, x ~ₜ y ⇔ d x y < t is an equivalence (`equivalence`),
-- nested in t (`nested`). The ℕ-valued version with the
-- converse from partitions is `Algebra.UltrametricPartition`. "Never merged" (−∞ in the roadmap) is not
-- represented; use a separate top level instead.
module Algebra.RationalUltrametric where

open import Data.Rational.Base using (ℚ; 0ℚ; _<_; _≤_; _⊔_; _*_; Positive)
open import Data.Rational.Properties using (≤-<-trans; <-≤-trans; ⊔-sel)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; sym; subst; cong; trans)
open import Relation.Binary.Structures using (IsEquivalence)

record Ultrametric {a} (A : Set a) : Set a where
  field
    d : A → A → ℚ
    d-self : ∀ x → d x x ≡ 0ℚ
    d-sym : ∀ x y → d x y ≡ d y x
    strong : ∀ x y z → d x z ≤ d x y ⊔ d y z

module _ {a} {A : Set a} (U : Ultrametric A) where
  open Ultrametric U

  equivalence : ∀ t → 0ℚ < t → IsEquivalence (λ x y → d x y < t)
  equivalence t t>0 = record
    { refl = λ {x} → subst (_< t) (sym (d-self x)) t>0
    ; sym = λ {x} {y} h → subst (_< t) (d-sym x y) h
    ; trans = λ {x} {y} {z} h k → ≤-<-trans (strong x y z) (lub< h k) }
    where
    lub< : ∀ {p q} → p < t → q < t → p ⊔ q < t
    lub< {p} {q} h k with ⊔-sel p q
    ... | inj₁ e = subst (_< t) (sym e) h
    ... | inj₂ e = subst (_< t) (sym e) k

  nested : ∀ {s t x y} → s ≤ t → d x y < s → d x y < t
  nested s≤t h = <-≤-trans h s≤t
